# -*- coding: utf-8 -*-
# 版权所有 © 2026 小虫
"""Timely —— 核心层

职责：
  1. 本地数据存储（SQLite）：日程/任务、提醒计划、设置；
  2. 会议通知解析：.ics 日历邀请、.eml 邮件、粘贴文本；
  3. 提醒调度：按"提前 N 分钟"生成提醒计划，到点由界面层取走并弹窗；
  4. 导出：.ics 日历、.csv 清单。

仅使用标准库，可被 PyInstaller 直接打包。
"""

from __future__ import annotations

import calendar
import csv
import email
import io
import os
import quopri
import re
import shutil
import sqlite3
import tempfile
import threading
import unicodedata
import uuid
from contextlib import contextmanager
from datetime import date, datetime, time, timedelta, timezone
from email.header import decode_header, make_header
from html.parser import HTMLParser
from typing import Any, Dict, List, Optional
from urllib.parse import quote, urlparse

APP_NAME = "Timely"
APP_DIR_NAME = "Timely"
LEGACY_APP_DIR_NAME = "ScheduleAssistant"
LEGACY_ENV = "SCHEDULE_ASSISTANT_HOME"
AUTHOR = "小虫"
COPYRIGHT = "版权所有 © 2026 小虫"
MAX_IMPORT_BYTES = 20 * 1024 * 1024
MAX_IMPORT_CHARS = 4_000_000
MAX_HTML_CHARS = 4_000_000
MAX_ZIP_MEMBER_BYTES = 64 * 1024 * 1024  # xlsx/docx 内单个 XML 解压后的上限

DT_FMT = "%Y-%m-%d %H:%M"
DATE_FMT = "%Y-%m-%d"

# 提醒档位（分钟）：提前 1 天 / 提前 2 小时 / 提前 15 分钟 / 到点
REMIND_PRESETS = [
    ("提前 1 天", 1440),
    ("提前 2 小时", 120),
    ("提前 1 小时", 60),
    ("提前 30 分钟", 30),
    ("提前 15 分钟", 15),
    ("到点", 0),
]
DEFAULT_REMIND = "1440,15,0"
# 提醒调度窗口：到点后 30 分钟内按普通弹窗提醒；超出窗口但仍在 24 小时内的，
# 汇总成"错过的提醒"提示，不再静默作废。
REMIND_CATCHUP_MIN = 30
REMIND_KEEP_HOURS = 24

KIND_MEETING = "meeting"
KIND_TASK = "task"
KIND_LABEL = {KIND_MEETING: "会议", KIND_TASK: "任务"}
STATUS_PENDING = "pending"
STATUS_DONE = "done"
STATUS_CANCELLED = "cancelled"
STATUS_LABEL = {STATUS_PENDING: "待办", STATUS_DONE: "已完成", STATUS_CANCELLED: "已取消"}

# 重复规则：新建时按开始时间展开成多条独立条目
REPEAT_NONE = ""
REPEAT_DAILY = "daily"
REPEAT_WEEKLY = "weekly"
REPEAT_BIWEEKLY = "biweekly"
REPEAT_MONTHLY = "monthly"
REPEAT_LABEL = {
    REPEAT_NONE: "不重复",
    REPEAT_DAILY: "每日",
    REPEAT_WEEKLY: "每周",
    REPEAT_BIWEEKLY: "每两周",
    REPEAT_MONTHLY: "每月",
}
REPEAT_COUNTS = {
    REPEAT_DAILY: 30,
    REPEAT_WEEKLY: 8,
    REPEAT_BIWEEKLY: 8,
    REPEAT_MONTHLY: 12,
}
REPEAT_OPTIONS = [
    (REPEAT_NONE, "不重复"),
    (REPEAT_DAILY, "每日"),
    (REPEAT_WEEKLY, "每周"),
    (REPEAT_BIWEEKLY, "每两周"),
    (REPEAT_MONTHLY, "每月"),
]
# 重复周期长度（分钟）：提前量达到一个周期就没有意义，
# 否则每日例会的“今天到点”会和“明天提前 1 天”撞在同一分钟，弹两个同名窗
REPEAT_PERIOD_MIN = {
    REPEAT_DAILY: 24 * 60,
    REPEAT_WEEKLY: 7 * 24 * 60,
    REPEAT_BIWEEKLY: 14 * 24 * 60,
    REPEAT_MONTHLY: 30 * 24 * 60,
}

# 节假日安排表：off=放假休息，work=调休上班（补班日照常算工作日）
HOLIDAY_OFF = "off"
HOLIDAY_WORK = "work"
HOLIDAY_KIND_LABEL = {HOLIDAY_OFF: "放假", HOLIDAY_WORK: "上班"}
HOLIDAY_SUFFIXES = (".xlsx", ".csv", ".txt", ".tsv", ".ics", ".docx")
# 节假日日历分两类：中国节假日 / 其他国家节假日（每个国家一个日历）
HOLIDAY_CAT_CN = "cn"
HOLIDAY_CAT_OTHER = "other"
HOLIDAY_CAT_LABEL = {HOLIDAY_CAT_CN: "中国节假日", HOLIDAY_CAT_OTHER: "其他国家节假日"}
CALENDAR_CN_ID = "cn"
CALENDAR_CN_NAME = "中国"
ALL_CALENDARS = "*"  # 旧版重复组“跳过”未记日历时的兼容标记：全部日历


def skip_lead_minutes(repeat: str) -> int:
    """该重复规则下不再生成的提前量阈值（0 表示不限制）。"""
    return REPEAT_PERIOD_MIN.get((repeat or "").strip(), 0)
# 结束重复的三种口径（after 保留锚点本场，from 连锚点一起结束，all 连历史一起删）
SERIES_END_REASON = {
    "after": "结束本次之后",
    "from": "结束本次及以后",
    "all": "删除整个重复组",
}

# 时间轴：每天显示 06:00-24:00，阻断按 15 分钟吸附，默认 1 小时
DAY_START_HOUR = 6
DAY_END_HOUR = 24
BLOCK_STEP_MIN = 15
BLOCK_DEFAULT_MIN = 60
BLOCK_DURATIONS = [30, 60, 90, 120]
BLOCK_LABEL = "阻断"


# ---------------------------------------------------------------------------
# 路径与时间工具
# ---------------------------------------------------------------------------

def _migrate_legacy_data(base: str) -> None:
    """更名迁移：旧版数据目录整体复制到新目录，旧目录原样保留。

    先复制到临时目录再改名，避免中途失败留下半套数据挡住后续迁移。
    """
    old = os.path.join(base, LEGACY_APP_DIR_NAME)
    new = os.path.join(base, APP_DIR_NAME)
    if not os.path.isdir(old) or os.path.exists(new):
        return
    tmp = new + ".migrating"
    try:
        if os.path.isdir(tmp):
            shutil.rmtree(tmp, ignore_errors=True)
        shutil.copytree(old, tmp)
        os.replace(tmp, new)
    except OSError:
        shutil.rmtree(tmp, ignore_errors=True)


def data_dir() -> str:
    """数据目录：默认 %APPDATA%\\Timely，可用环境变量 TIMELY_HOME 覆盖。

    旧环境变量 SCHEDULE_ASSISTANT_HOME 仍然认，首次运行会把旧目录数据迁移过来。
    """
    custom = os.environ.get("TIMELY_HOME") or os.environ.get(LEGACY_ENV)
    if not custom:
        base = os.environ.get("APPDATA") or os.path.expanduser("~")
        _migrate_legacy_data(base)
        custom = os.path.join(base, APP_DIR_NAME)
    os.makedirs(custom, exist_ok=True)
    return custom


def is_network_path(path: str) -> bool:
    """UNC 或 // 开头的共享路径；用于拦截会触发远程访问的设置项。"""
    s = str(path or "").strip()
    return s.startswith("\\\\") or s.startswith("//")


def db_path() -> str:
    return os.path.join(data_dir(), "schedule.db")


def now_dt() -> datetime:
    return datetime.now()


def to_iso(dt: Optional[datetime]) -> Optional[str]:
    """项目统一使用本机“墙钟时间”存储：不带时区，改系统时区不会自动换算。"""
    if not dt:
        return None
    if dt.tzinfo is not None:  # 统一落到本机时间再格式化
        dt = dt.astimezone().replace(tzinfo=None)
    return dt.strftime(DT_FMT)


def from_iso(s: Optional[str]) -> Optional[datetime]:
    if not s:
        return None
    return datetime.strptime(s, DT_FMT)


def fmt_range(ev: Dict[str, Any], with_date: bool = True, today: Optional[date] = None) -> str:
    """列表里显示的时间段：11-20 14:00-15:30 / 明天 09:30。"""
    st = from_iso(ev.get("start"))
    if not st:
        return "未定时间"
    en = from_iso(ev.get("end"))
    if with_date:
        today = today or date.today()
        delta = (st.date() - today).days
        if delta == 0:
            head = "今天 "
        elif delta == 1:
            head = "明天 "
        elif delta == 2:
            head = "后天 "
        else:
            head = st.strftime("%m-%d ")
    else:
        head = ""
    if ev.get("all_day"):
        days = (en.date() - st.date()).days if en and en > st else 1
        if days <= 1:
            return head + "全天"
        return head + f"全天 · 至 {(en - timedelta(days=1)):%m-%d}"
    tail = st.strftime("%H:%M")
    if en and en > st:
        if en.date() == st.date():
            tail += "-" + en.strftime("%H:%M")
        else:
            tail += "-" + en.strftime("%m-%d %H:%M")
    return head + tail


def remind_text(remind: str) -> str:
    """把 '1440,15,0' 转成可读文案。"""
    labels = {m: n for n, m in REMIND_PRESETS}
    parts = []
    for item in str(remind or "").split(","):
        item = item.strip()
        if not item.lstrip("-").isdigit():
            continue
        m = int(item)
        parts.append(labels.get(m, f"提前 {m} 分钟" if m > 0 else "到点"))
    return " · ".join(parts) if parts else "不提醒"


def _weekday_cn(ch: str) -> Optional[int]:
    """周一=0 ... 周日=6"""
    mapping = {"一": 0, "二": 1, "三": 2, "四": 3, "五": 4, "六": 5, "日": 6, "天": 6,
               "1": 0, "2": 1, "3": 2, "4": 3, "5": 4, "6": 5, "7": 6}
    return mapping.get(ch)


EN_WEEKDAY = {"MO": 0, "TU": 1, "WE": 2, "TH": 3, "FR": 4, "SA": 5, "SU": 6}


def _byday_weekday(code: str) -> Optional[int]:
    """RFC5545 BYDAY 码：MO/TU/…，可带 1MO、-1FR 等序号前缀；也兼容中文/数字。"""
    code = (code or "").strip().upper()
    if not code:
        return None
    if code[-2:] in EN_WEEKDAY:
        return EN_WEEKDAY[code[-2:]]
    return _weekday_cn(code[-1])


def _add_months(dt: datetime, n: int) -> datetime:
    y = dt.year + (dt.month - 1 + n) // 12
    m = (dt.month - 1 + n) % 12 + 1
    if y > 9999:
        raise ValueError("year out of range")
    d = min(dt.day, calendar.monthrange(y, m)[1])
    return dt.replace(year=y, month=m, day=d)


def _add_years_clamped(dt: datetime, n: int) -> datetime:
    """年度重复：2 月 29 日在平年落到 2 月 28 日，不抛异常。"""
    y = dt.year + n
    if y > 9999:
        raise ValueError("year out of range")
    d = min(dt.day, calendar.monthrange(y, dt.month)[1])
    return dt.replace(year=y, day=d)


def start_of_week(d: date) -> date:
    """周一为一周起点。"""
    return d - timedelta(days=d.weekday())


def snap_dt(dt: datetime, step: int = BLOCK_STEP_MIN) -> datetime:
    """向上/向下吸附到最近的 step 分钟，秒和微秒清零。"""
    step = max(1, int(step))
    dt = dt.replace(second=0, microsecond=0)
    total = dt.hour * 60 + dt.minute
    rounded = int(round(total / step) * step)
    return (dt.replace(hour=0, minute=0) + timedelta(minutes=rounded))


def block_end(start: datetime, minutes: int = BLOCK_DEFAULT_MIN) -> datetime:
    return start + timedelta(minutes=max(BLOCK_STEP_MIN, int(minutes)))


def ranges_overlap(a0: datetime, a1: datetime, b0: datetime, b1: datetime) -> bool:
    """半开区间 [a0,a1) 与 [b0,b1) 是否重叠。"""
    return a0 < b1 and b0 < a1


# ---------------------------------------------------------------------------
# 存储层
# ---------------------------------------------------------------------------

SCHEMA = """
CREATE TABLE IF NOT EXISTS events (
    id         INTEGER PRIMARY KEY AUTOINCREMENT,
    title      TEXT NOT NULL,
    kind       TEXT NOT NULL DEFAULT 'meeting',
    start      TEXT,
    end        TEXT,
    all_day    INTEGER NOT NULL DEFAULT 0,
    location   TEXT DEFAULT '',
    link       TEXT DEFAULT '',
    organizer  TEXT DEFAULT '',
    attendees  TEXT DEFAULT '',
    note       TEXT DEFAULT '',
    status     TEXT NOT NULL DEFAULT 'pending',
    priority   TEXT NOT NULL DEFAULT 'normal',
    remind     TEXT NOT NULL DEFAULT '',
    project    TEXT DEFAULT '',
    tags       TEXT DEFAULT '',
    series_id  TEXT DEFAULT '',
    repeat     TEXT DEFAULT '',
    source     TEXT DEFAULT 'manual',
    source_ref TEXT DEFAULT '',
    created    TEXT NOT NULL,
    updated    TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS idx_events_start ON events(start);
CREATE INDEX IF NOT EXISTS idx_events_status ON events(status);

CREATE TABLE IF NOT EXISTS series (
    id      TEXT PRIMARY KEY,
    title   TEXT DEFAULT '',
    rule    TEXT DEFAULT '',
    head    TEXT DEFAULT '',
    skip_nonwork INTEGER NOT NULL DEFAULT 0,
    calendars TEXT DEFAULT '',
    ended   TEXT DEFAULT '',
    reason  TEXT DEFAULT '',
    created TEXT NOT NULL,
    updated TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS holiday_calendars (
    id       TEXT PRIMARY KEY,
    name     TEXT NOT NULL,
    category TEXT NOT NULL DEFAULT 'other',
    source   TEXT DEFAULT '',
    updated  TEXT DEFAULT '',
    created  TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS holidays (
    calendar_id TEXT NOT NULL,
    day         TEXT NOT NULL,
    kind        TEXT NOT NULL DEFAULT 'off',
    name        TEXT DEFAULT '',
    PRIMARY KEY (calendar_id, day)
);

CREATE TABLE IF NOT EXISTS blocks (
    id       INTEGER PRIMARY KEY AUTOINCREMENT,
    task_id  INTEGER NOT NULL,
    start    TEXT NOT NULL,
    end      TEXT NOT NULL,
    created  TEXT NOT NULL,
    updated  TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS idx_blocks_start ON blocks(start);
CREATE INDEX IF NOT EXISTS idx_blocks_task ON blocks(task_id);

CREATE TABLE IF NOT EXISTS reminders (
    id       INTEGER PRIMARY KEY AUTOINCREMENT,
    event_id INTEGER NOT NULL,
    fire_at  TEXT NOT NULL,
    offset   INTEGER NOT NULL,
    state    INTEGER NOT NULL DEFAULT 0,
    fired_at TEXT
);
CREATE INDEX IF NOT EXISTS idx_rem_fire ON reminders(fire_at, state);

CREATE TABLE IF NOT EXISTS settings (
    key   TEXT PRIMARY KEY,
    value TEXT
);
"""


class Store:
    """线程安全的 SQLite 存储封装。"""

    def __init__(self, path: Optional[str] = None):
        self.path = path or db_path()
        self._lock = threading.RLock()
        self._batch_depth = 0
        self.rev = 0  # 数据变更计数，供发布时判断是否需要重写
        self.conn = sqlite3.connect(self.path, check_same_thread=False)
        self.conn.execute("PRAGMA busy_timeout=3000")
        self.conn.row_factory = sqlite3.Row
        with self._lock:
            self.conn.executescript(SCHEMA)
            cols = [r[1] for r in self.conn.execute("PRAGMA table_info(events)").fetchall()]
            if "link" not in cols:  # 旧库升级
                self.conn.execute("ALTER TABLE events ADD COLUMN link TEXT DEFAULT ''")
                rows = self.conn.execute(
                    "SELECT id, location, note FROM events WHERE COALESCE(link,'')=''").fetchall()
                for r in rows:
                    u = _best_url(r["location"], require_hint=True) or _best_url(r["note"], require_hint=True)
                    if u:
                        self.conn.execute("UPDATE events SET link=? WHERE id=?", (u, r["id"]))
            for col in ("project", "tags", "series_id", "repeat"):
                if col not in cols:
                    self.conn.execute(f"ALTER TABLE events ADD COLUMN {col} TEXT DEFAULT ''")
            scols = [r[1] for r in self.conn.execute("PRAGMA table_info(series)").fetchall()]
            if "skip_nonwork" not in scols:  # 旧库升级
                self.conn.execute(
                    "ALTER TABLE series ADD COLUMN skip_nonwork INTEGER NOT NULL DEFAULT 0")
            if "calendars" not in scols:
                self.conn.execute("ALTER TABLE series ADD COLUMN calendars TEXT DEFAULT ''")
                # 升级前已勾选跳过的重复组当时只认全表，按“全部日历”处理
                self.conn.execute(
                    "UPDATE series SET calendars=? WHERE skip_nonwork=1 "
                    "AND COALESCE(calendars,'')=''", (ALL_CALENDARS,))
            self._migrate_holidays_table()
            self.conn.commit()

    def _migrate_holidays_table(self) -> None:
        """旧版单日历 holidays(day PK) → 多日历 holidays(calendar_id, day PK)。"""
        hcols = [r[1] for r in self.conn.execute("PRAGMA table_info(holidays)").fetchall()]
        stamp = to_iso(datetime.now())
        if hcols and "calendar_id" not in hcols:
            old_rows = self.conn.execute(
                "SELECT day, kind, name FROM holidays ORDER BY day ASC").fetchall()
            self.conn.execute("ALTER TABLE holidays RENAME TO holidays_legacy")
            self.conn.execute(
                "CREATE TABLE holidays (calendar_id TEXT NOT NULL, day TEXT NOT NULL, "
                "kind TEXT NOT NULL DEFAULT 'off', name TEXT DEFAULT '', "
                "PRIMARY KEY (calendar_id, day))")
            if old_rows:
                src = self.get_setting("holiday_source", "")
                hit = "尼日利亚" in src or any("尼日利亚" in (r["name"] or "") for r in old_rows)
                if hit:
                    cid, cname, ccat = "nigeria", "尼日利亚", HOLIDAY_CAT_OTHER
                else:
                    cid, cname, ccat = "other", "其他国家", HOLIDAY_CAT_OTHER
                self.conn.execute(
                    "INSERT OR IGNORE INTO holiday_calendars(id,name,category,source,updated,created) "
                    "VALUES(?,?,?,?,?,?)",
                    (cid, cname, ccat, src, self.get_setting("holiday_import_at", ""), stamp))
                self.conn.executemany(
                    "INSERT OR REPLACE INTO holidays(calendar_id,day,kind,name) VALUES(?,?,?,?)",
                    [(cid, r["day"], r["kind"], r["name"]) for r in old_rows])
            self.conn.execute("DROP TABLE holidays_legacy")
        self.conn.execute(
            "INSERT OR IGNORE INTO holiday_calendars(id,name,category,created) VALUES(?,?,?,?)",
            (CALENDAR_CN_ID, CALENDAR_CN_NAME, HOLIDAY_CAT_CN, stamp))

    # -- 设置 ---------------------------------------------------------------
    def get_setting(self, key: str, default: str = "") -> str:
        with self._lock:
            row = self.conn.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
        return row[0] if row else default

    def set_setting(self, key: str, value: str) -> None:
        with self._lock:
            self.conn.execute(
                "INSERT INTO settings(key,value) VALUES(?,?) "
                "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (key, value))
            self.conn.commit()

    def default_remind(self) -> str:
        return self.get_setting("default_remind", DEFAULT_REMIND)

    # -- 日程 ---------------------------------------------------------------
    def save_event(self, ev: Dict[str, Any]) -> int:
        """新增或更新（带 id 视为更新），并重建提醒计划。"""
        stamp = to_iso(datetime.now())
        fields = {
            "title": (ev.get("title") or "").strip() or "未命名",
            "kind": ev.get("kind") or KIND_MEETING,
            "start": ev.get("start"),
            "end": ev.get("end"),
            "all_day": 1 if ev.get("all_day") else 0,
            "location": (ev.get("location") or "").strip(),
            "link": (ev.get("link") or "").strip(),
            "organizer": (ev.get("organizer") or "").strip(),
            "attendees": (ev.get("attendees") or "").strip(),
            "note": (ev.get("note") or "").strip(),
            "status": ev.get("status") or STATUS_PENDING,
            "priority": ev.get("priority") or "normal",
            "remind": ev.get("remind") if ev.get("remind") is not None else self.default_remind(),
            "project": (ev.get("project") or "").strip(),
            "tags": normalize_tags(ev.get("tags") or ""),
            "series_id": (ev.get("series_id") or "").strip(),
            "repeat": (ev.get("repeat") or "").strip(),
            "source": ev.get("source") or "manual",
            "source_ref": ev.get("source_ref") or "",
        }
        with self._lock:
            if ev.get("id"):
                eid = int(ev["id"])
                cur = self.conn.execute("SELECT * FROM events WHERE id=?", (eid,)).fetchone()
                if not cur:
                    raise KeyError(f"event {eid} not found")
                base = dict(cur)
                vals = []
                for k, f in fields.items():
                    # 更新时未传的字段沿用原值，避免把已完成/提醒档位重置；
                    # 标题传空串时也不能把原题改成“未命名”
                    if k in ev and ev.get(k) is not None:
                        if k == "title" and not str(ev.get("title") or "").strip():
                            vals.append(base.get("title") or f)
                        else:
                            vals.append(f)
                    else:
                        vals.append(base.get(k, f))
                sets = ",".join(f"{k}=?" for k in fields)
                n = self.conn.execute(
                    f"UPDATE events SET {sets}, updated=? WHERE id=?",
                    vals + [stamp, eid]).rowcount
                if n == 0:
                    raise KeyError(f"event {eid} not found")
                # 任务改成会议后，原时间阻断不再成立，一并清除
                if (base.get("kind") == KIND_TASK and "kind" in ev
                        and ev.get("kind") == KIND_MEETING):
                    self.conn.execute("DELETE FROM blocks WHERE task_id=?", (eid,))
            else:
                cols = list(fields.keys())
                eid = self._insert(fields, cols, stamp)
            try:
                self._rebuild_reminders(eid)
                if self._batch_depth == 0:
                    self.conn.commit()
            except Exception:
                if self._batch_depth == 0:
                    self.conn.rollback()
                raise
            self.rev += 1
        return eid

    @contextmanager
    def batch(self):
        """把多次写入合成一个事务；异常时整体回滚，供批量导入使用。"""
        with self._lock:
            self._batch_depth += 1
            try:
                yield
            except Exception:
                if self._batch_depth == 1:
                    self.conn.rollback()
                raise
            else:
                if self._batch_depth == 1:
                    self.conn.commit()
            finally:
                self._batch_depth -= 1

    def _insert(self, fields: Dict[str, Any], cols: List[str], stamp: str) -> int:
        sql = f"INSERT INTO events({','.join(cols)},created,updated) VALUES({','.join('?' * len(cols))},?,?)"
        cur = self.conn.execute(sql, list(fields.values()) + [stamp, stamp])
        return int(cur.lastrowid)

    def delete_event(self, eid: int) -> None:
        with self._lock:
            row = self.conn.execute("SELECT series_id FROM events WHERE id=?", (eid,)).fetchone()
            sid = (row["series_id"] or "") if row else ""
            self.conn.execute("DELETE FROM blocks WHERE task_id=?", (eid,))
            self.conn.execute("DELETE FROM reminders WHERE event_id=?", (eid,))
            self.conn.execute("DELETE FROM events WHERE id=?", (eid,))
            self._prune_series(sid)
            self.conn.commit()
            self.rev += 1

    def _prune_series(self, series_id: str) -> None:
        """组内条目全部删完后清掉组元数据，避免留下空壳。"""
        sid = (series_id or "").strip()
        if not sid:
            return
        n = self.conn.execute("SELECT COUNT(*) FROM events WHERE series_id=?",
                              (sid,)).fetchone()[0]
        if not n:
            self.conn.execute("DELETE FROM series WHERE id=?", (sid,))

    @staticmethod
    def _valid_ids(ids: Any) -> List[int]:
        out: List[int] = []
        for raw in ids or []:
            try:
                val = int(raw)
            except (TypeError, ValueError):
                continue
            if val > 0 and val not in out:
                out.append(val)
        return out

    def set_status_many(self, ids: List[int], status: str) -> int:
        """批量更新状态；完成/取消后停止提醒，恢复待办时重建提醒。"""
        valid = self._valid_ids(ids)
        stamp = to_iso(datetime.now())
        with self.batch():
            for eid in valid:
                self.conn.execute("UPDATE events SET status=?, updated=? WHERE id=?",
                                  (status, stamp, eid))
                if status != STATUS_PENDING:
                    self.conn.execute(
                        "UPDATE reminders SET state=2 WHERE event_id=? AND state=0", (eid,))
                else:
                    self._rebuild_reminders(eid)
        self.rev += 1
        return len(valid)

    def delete_events_many(self, ids: List[int]) -> int:
        valid = self._valid_ids(ids)
        sids: List[str] = []
        with self.batch():
            for eid in valid:
                row = self.conn.execute("SELECT series_id FROM events WHERE id=?",
                                        (eid,)).fetchone()
                sid = (row["series_id"] or "") if row else ""
                if sid and sid not in sids:
                    sids.append(sid)
                self.conn.execute("DELETE FROM blocks WHERE task_id=?", (eid,))
                self.conn.execute("DELETE FROM reminders WHERE event_id=?", (eid,))
                self.conn.execute("DELETE FROM events WHERE id=?", (eid,))
            for sid in sids:
                self._prune_series(sid)
        self.rev += 1
        return len(valid)

    def set_remind_many(self, ids: List[int], remind: str) -> int:
        valid = self._valid_ids(ids)
        stamp = to_iso(datetime.now())
        with self.batch():
            for eid in valid:
                self.conn.execute("UPDATE events SET remind=?, updated=? WHERE id=?",
                                  (remind, stamp, eid))
                self._rebuild_reminders(eid)
        self.rev += 1
        return len(valid)
    def list_series_events(self, series_id: str) -> List[Dict[str, Any]]:
        if not series_id:
            return []
        with self._lock:
            rows = self.conn.execute(
                "SELECT * FROM events WHERE series_id=? ORDER BY start ASC, id ASC",
                (series_id,)).fetchall()
        return [dict(r) for r in rows]

    def update_series(self, series_id: str, ev: Dict[str, Any]) -> int:
        """整组更新公共字段；保留各场时间、状态与类型。"""
        series_id = (series_id or "").strip()
        if not series_id:
            return 0
        rows = self.list_series_events(series_id)
        allowed = ("title", "location", "link", "organizer", "attendees", "note",
                   "priority", "remind", "project", "tags")
        item = {k: v for k, v in ev.items() if k in allowed}
        with self.batch():
            for row in rows:
                merged = dict(item)
                merged["id"] = row["id"]
                self.save_event(merged)
        if item.get("title"):
            self.upsert_series(series_id, title=item["title"])
        return len(rows)

    # -- 重复组 -------------------------------------------------------------
    def get_series(self, series_id: str) -> Optional[Dict[str, Any]]:
        sid = (series_id or "").strip()
        if not sid:
            return None
        with self._lock:
            row = self.conn.execute("SELECT * FROM series WHERE id=?", (sid,)).fetchone()
        return dict(row) if row else None

    def upsert_series(self, series_id: str, title: Optional[str] = None,
                      rule: Optional[str] = None, head: Optional[str] = None,
                      skip_nonwork: Optional[int] = None,
                      calendars: Optional[str] = None) -> None:
        """登记/更新重复组元数据；已有记录只改传入的字段。"""
        sid = (series_id or "").strip()
        if not sid:
            return
        stamp = to_iso(datetime.now())
        with self._lock:
            row = self.conn.execute("SELECT * FROM series WHERE id=?", (sid,)).fetchone()
            if row:
                sets, args = [], []
                for key, val in (("title", title), ("rule", rule), ("head", head)):
                    if val:
                        sets.append(f"{key}=?")
                        args.append(val)
                if skip_nonwork is not None:
                    sets.append("skip_nonwork=?")
                    args.append(1 if skip_nonwork else 0)
                if calendars is not None:
                    sets.append("calendars=?")
                    args.append(calendars)
                if sets:
                    self.conn.execute(
                        f"UPDATE series SET {','.join(sets)}, updated=? WHERE id=?",
                        args + [stamp, sid])
            else:
                self.conn.execute(
                    "INSERT INTO series(id,title,rule,head,skip_nonwork,calendars,ended,reason,created,updated) "
                    "VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (sid, title or "", rule or "", head or "",
                     1 if skip_nonwork else 0, calendars or "", "", "", stamp, stamp))
            if self._batch_depth == 0:
                self.conn.commit()

    def series_info(self, series_id: str) -> Dict[str, Any]:
        """重复组概况：场次统计 + 是否已结束；没有元数据时按条目现算。"""
        sid = (series_id or "").strip()
        rows = self.list_series_events(sid)
        meta = self.get_series(sid) or {}
        now = to_iso(datetime.now())
        pending = [r for r in rows if r.get("status") == STATUS_PENDING]
        future = [r for r in pending if (r.get("start") or "") >= now]
        first = rows[0] if rows else {}
        last = rows[-1] if rows else {}
        cals = self.list_calendars()
        id_to_name = {c["id"]: c["name"] for c in cals}
        raw_cal = meta.get("calendars") if meta else None
        if raw_cal is None:
            raw_cal = ALL_CALENDARS if meta.get("skip_nonwork") else ""
        raw_cal = (raw_cal or "").strip()
        if raw_cal == ALL_CALENDARS:
            cal_ids = [c["id"] for c in cals]
        else:
            # 已删除的日历不再计入，避免界面显示原始 id
            cal_ids = [c for c in raw_cal.split(",") if c in id_to_name]
        return {
            "id": sid,
            "title": meta.get("title") or (first.get("title") or ""),
            "rule": meta.get("rule") or (first.get("repeat") or ""),
            "skip_nonwork": 1 if meta.get("skip_nonwork") else 0,
            "calendars": cal_ids,
            "calendar_names": [id_to_name.get(c, c) for c in cal_ids],
            "ended": meta.get("ended") or "",
            "reason": meta.get("reason") or "",
            "total": len(rows),
            "pending": len(pending),
            "future": len(future),
            "done": len([r for r in rows if r.get("status") == STATUS_DONE]),
            "cancelled": len([r for r in rows if r.get("status") == STATUS_CANCELLED]),
            "first": first.get("start") or "",
            "last": last.get("start") or "",
        }

    # -- 节假日日历（中国 / 其他国家） ------------------------------------
    def list_calendars(self) -> List[Dict[str, Any]]:
        with self._lock:
            rows = self.conn.execute(
                "SELECT * FROM holiday_calendars").fetchall()
        cals = [dict(r) for r in rows]
        cals.sort(key=lambda c: (0 if c.get("category") == HOLIDAY_CAT_CN else 1,
                                  c.get("created") or "", c.get("id") or ""))
        for c in cals:
            c["summary"] = self.holiday_summary(c["id"])
            c["count"] = c["summary"]["total"]
        return cals

    def get_calendar(self, calendar_id: str) -> Optional[Dict[str, Any]]:
        cid = (calendar_id or "").strip()
        if not cid:
            return None
        with self._lock:
            row = self.conn.execute(
                "SELECT * FROM holiday_calendars WHERE id=?", (cid,)).fetchone()
        return dict(row) if row else None

    def add_calendar(self, name: str,
                     category: str = HOLIDAY_CAT_OTHER) -> Dict[str, Any]:
        """新增一个国家/地区节假日日历。"""
        name = (name or "").strip()
        if not name:
            raise ValueError("请填写日历名称。")
        if len(name) > 20:
            raise ValueError("日历名称不能超过 20 个字。")
        with self._lock:
            for r in self.conn.execute("SELECT name FROM holiday_calendars").fetchall():
                if (r["name"] or "").strip() == name:
                    raise ValueError(f"已有同名日历“{name}”。")
            cid = "cal-" + uuid.uuid4().hex[:8]
            stamp = to_iso(datetime.now())
            cat = HOLIDAY_CAT_CN if category == HOLIDAY_CAT_CN else HOLIDAY_CAT_OTHER
            self.conn.execute(
                "INSERT INTO holiday_calendars(id,name,category,created) VALUES(?,?,?,?)",
                (cid, name, cat, stamp))
            self.conn.commit()
        self.rev += 1
        return {"id": cid, "name": name, "category": cat}

    def delete_calendar(self, calendar_id: str) -> bool:
        """删除其他国家日历（中国日历固定保留）；连带清掉其日期。"""
        cid = (calendar_id or "").strip()
        if not cid or cid == CALENDAR_CN_ID:
            return False
        with self._lock:
            self.conn.execute("DELETE FROM holidays WHERE calendar_id=?", (cid,))
            n = self.conn.execute(
                "DELETE FROM holiday_calendars WHERE id=?", (cid,)).rowcount
            self.conn.commit()
            if n:
                self.rev += 1
        return bool(n)

    def set_calendar_source(self, calendar_id: str, source: str) -> None:
        with self._lock:
            self.conn.execute(
                "UPDATE holiday_calendars SET source=?, updated=? WHERE id=?",
                ((source or "").strip()[:120], to_iso(datetime.now()), calendar_id))
            self.conn.commit()

    def list_holidays(self, calendar_id: Optional[str] = None) -> List[Dict[str, Any]]:
        with self._lock:
            if calendar_id:
                rows = self.conn.execute(
                    "SELECT calendar_id, day, kind, name FROM holidays WHERE calendar_id=? "
                    "ORDER BY day ASC", (calendar_id,)).fetchall()
            else:
                rows = self.conn.execute(
                    "SELECT calendar_id, day, kind, name FROM holidays "
                    "ORDER BY day ASC, calendar_id ASC").fetchall()
        return [dict(r) for r in rows]

    def holiday_map(self, calendar_ids: Optional[List[str]] = None) -> Dict[str, str]:
        """合并指定日历（不传则全部）的 日期 -> off/work；多日历冲突时“放假”优先。"""
        with self._lock:
            if calendar_ids is None:
                rows = self.conn.execute("SELECT day, kind FROM holidays").fetchall()
            else:
                ids = [str(c).strip() for c in calendar_ids if str(c).strip()]
                if not ids:
                    return {}
                qs = ",".join("?" * len(ids))
                rows = self.conn.execute(
                    f"SELECT day, kind FROM holidays WHERE calendar_id IN ({qs})", ids).fetchall()
        out: Dict[str, str] = {}
        for r in rows:
            day, kind = r["day"], r["kind"]
            if out.get(day) == HOLIDAY_OFF:
                continue
            if kind == HOLIDAY_OFF or day not in out:
                out[day] = kind
        return out

    def holiday_summary(self, calendar_id: Optional[str] = None) -> Dict[str, Any]:
        rows = self.list_holidays(calendar_id)
        years = sorted({r["day"][:4] for r in rows if r.get("day")})
        work = len([r for r in rows if r.get("kind") == HOLIDAY_WORK])
        return {"total": len(rows), "off": len(rows) - work, "work": work,
                "years": years}

    def replace_holiday_years(self, entries: List[Dict[str, Any]],
                              calendar_id: str = CALENDAR_CN_ID) -> Dict[str, Any]:
        """按年份整年覆盖指定日历：表里出现的年份先清掉旧记录，再写入新记录。"""
        cid = (calendar_id or CALENDAR_CN_ID).strip()
        if not self.get_calendar(cid):
            raise ValueError("节假日日历不存在。")
        clean: Dict[str, Dict[str, str]] = {}
        for e in entries or []:
            day = str(e.get("day") or "").strip()
            if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", day):
                continue
            try:
                date.fromisoformat(day)
            except ValueError:
                continue
            kind = HOLIDAY_WORK if e.get("kind") == HOLIDAY_WORK else HOLIDAY_OFF
            clean[day] = {"day": day, "kind": kind,
                          "name": str(e.get("name") or "").strip()[:80]}
        if not clean:
            return {"years": [], "total": 0, "off": 0, "work": 0}
        years = sorted({d[:4] for d in clean})
        with self.batch():
            for y in years:
                self.conn.execute(
                    "DELETE FROM holidays WHERE calendar_id=? AND day LIKE ?",
                    (cid, y + "-%"))
            self.conn.executemany(
                "INSERT INTO holidays(calendar_id,day,kind,name) VALUES(?,?,?,?) "
                "ON CONFLICT(calendar_id,day) DO UPDATE SET kind=excluded.kind, "
                "name=excluded.name",
                [(cid, e["day"], e["kind"], e["name"]) for e in clean.values()])
            self.conn.execute(
                "UPDATE holiday_calendars SET updated=? WHERE id=?",
                (to_iso(datetime.now()), cid))
        self.rev += 1
        work = len([e for e in clean.values() if e["kind"] == HOLIDAY_WORK])
        return {"years": years, "total": len(clean),
                "off": len(clean) - work, "work": work, "calendar_id": cid}

    def clear_holidays(self, calendar_id: Optional[str] = None) -> int:
        with self._lock:
            if calendar_id:
                n = self.conn.execute(
                    "DELETE FROM holidays WHERE calendar_id=?", (calendar_id,)).rowcount
                self.conn.execute(
                    "UPDATE holiday_calendars SET updated=? WHERE id=?",
                    (to_iso(datetime.now()), calendar_id))
            else:
                n = self.conn.execute("DELETE FROM holidays").rowcount
            self.conn.commit()
            self.rev += 1
        return int(n)

    def series_end_preview(self, series_id: str, anchor_id: int) -> Dict[str, int]:
        """三种结束方式各自会移除多少场，供确认框如实显示。"""
        rows = self.list_series_events(series_id)
        anchor = next((r for r in rows if int(r["id"]) == int(anchor_id)), None)
        cut = (anchor or {}).get("start") or ""
        after = from_ = 0
        for r in rows:
            if r.get("status") != STATUS_PENDING or not cut:
                continue
            start = r.get("start") or ""
            if start > cut:
                after += 1
                from_ += 1
            elif start == cut:
                from_ += 1
        return {"after": after, "from": from_, "all": len(rows),
                "total": len(rows), "kept_after": len(rows) - after}

    def end_series(self, series_id: str, mode: str = "after",
                   anchor_id: Optional[int] = None) -> Dict[str, Any]:
        """终止重复：after=保留锚点及之前，from=连锚点一起移除，all=删除整组。

        只移除 pending 场次；已完成/已取消的记录作为历史保留（all 除外）。
        """
        sid = (series_id or "").strip()
        rows = self.list_series_events(sid)
        if not sid or not rows:
            return {"removed": 0, "kept": 0, "total": 0, "ended": ""}
        anchor = None
        if anchor_id is not None:
            anchor = next((r for r in rows if int(r["id"]) == int(anchor_id)), None)
        cut = (anchor or {}).get("start") or to_iso(datetime.now())
        targets: List[Dict[str, Any]] = []
        if mode == "all":
            targets = list(rows)
        else:
            for r in rows:
                start = r.get("start") or ""
                hit = (start >= cut) if mode == "from" else (start > cut)
                if hit and r.get("status") == STATUS_PENDING:
                    targets.append(r)
        stamp = to_iso(datetime.now())
        with self.batch():
            for r in targets:
                eid = int(r["id"])
                self.conn.execute("DELETE FROM blocks WHERE task_id=?", (eid,))
                self.conn.execute("DELETE FROM reminders WHERE event_id=?", (eid,))
                self.conn.execute("DELETE FROM events WHERE id=?", (eid,))
            if mode == "all":
                self.conn.execute("DELETE FROM series WHERE id=?", (sid,))
            else:
                self.upsert_series(
                    sid, title=(anchor or rows[0]).get("title"),
                    rule=(anchor or rows[0]).get("repeat"),
                    head=rows[0].get("start"))
                self.conn.execute(
                    "UPDATE series SET ended=?, reason=?, updated=? WHERE id=?",
                    (stamp, SERIES_END_REASON.get(mode, mode), stamp, sid))
            self.conn.commit()
        self.rev += 1
        return {"removed": len(targets), "kept": len(rows) - len(targets),
                "total": len(rows), "ended": "" if mode == "all" else stamp}

    def distinct_projects(self) -> List[str]:
        with self._lock:
            rows = self.conn.execute(
                "SELECT DISTINCT project FROM events WHERE COALESCE(project,'')<>'' "
                "ORDER BY project ASC").fetchall()
        return [r[0] for r in rows]

    def distinct_tags(self) -> List[str]:
        tags: List[str] = []
        for row in self.list_events(limit=2000):
            for tag in normalize_tags(row.get("tags") or "").split("，"):
                if tag and tag not in tags:
                    tags.append(tag)
        return sorted(tags)

    def set_status(self, eid: int, status: str) -> None:
        with self._lock:
            self.conn.execute("UPDATE events SET status=?, updated=? WHERE id=?",
                              (status, to_iso(datetime.now()), eid))
            if status != STATUS_PENDING:
                # 完成/取消后不再弹提醒
                self.conn.execute("UPDATE reminders SET state=2 WHERE event_id=? AND state=0", (eid,))
            else:
                # 撤销完成/取消后要重新排提醒，否则这条日程再也不会响
                self._rebuild_reminders(eid)
            self.conn.commit()
            self.rev += 1

    def get_event(self, eid: int) -> Optional[Dict[str, Any]]:
        with self._lock:
            row = self.conn.execute("SELECT * FROM events WHERE id=?", (eid,)).fetchone()
        return dict(row) if row else None

    def list_events(self, start: Optional[str] = None, end: Optional[str] = None,
                    kind: Optional[str] = None, status: Optional[str] = None,
                    keyword: str = "", project: Optional[str] = None,
                    tag: Optional[str] = None, limit: int = 2000) -> List[Dict[str, Any]]:
        sql = "SELECT * FROM events WHERE 1=1"
        args: List[Any] = []
        if start:
            # 区间重叠：有结束时间按 [start,end) 判，没有结束时间按时间点判
            sql += (" AND (CASE WHEN COALESCE(end,'')='' THEN start>=? "
                    "ELSE end>? END)")
            args += [start, start]
        if end:
            sql += " AND start<?"
            args.append(end)
        if kind:
            sql += " AND kind=?"
            args.append(kind)
        if status:
            sql += " AND status=?"
            args.append(status)
        if keyword:
            # 转义 LIKE 通配符，避免搜 "%" 或 "_" 时命中全部/任意单字
            kw = (keyword.replace("!", "!!").replace("%", "!%")
                  .replace("_", "!_"))
            pattern = f"%{kw}%"
            sql += (" AND (title LIKE ? ESCAPE '!' OR location LIKE ? ESCAPE '!' "
                    "OR organizer LIKE ? ESCAPE '!' OR note LIKE ? ESCAPE '!' "
                    "OR attendees LIKE ? ESCAPE '!' OR link LIKE ? ESCAPE '!' "
                    "OR project LIKE ? ESCAPE '!' OR tags LIKE ? ESCAPE '!')")
            args += [pattern] * 8
        if project:
            sql += " AND project=?"
            args.append(project)
        if tag:
            # 标签是以中文逗号分隔的整串，按边界匹配，避免"评审"命中"预评审"
            sql += " AND instr('，'||COALESCE(tags,'')||'，', '，'||?||'，')>0"
            args.append(tag)
        sql += " ORDER BY COALESCE(start,'9999') ASC, id ASC LIMIT ?"
        args.append(limit)
        with self._lock:
            rows = self.conn.execute(sql, args).fetchall()
        return [dict(r) for r in rows]

    # -- 时间阻断 -----------------------------------------------------------
    def save_block(self, block: Dict[str, Any]) -> int:
        """新增或更新时间阻断；阻断只做时间预留，不生成提醒。"""
        tid = int(block.get("task_id") or 0)
        task = self.get_event(tid)
        if not task:
            raise KeyError(f"task {tid} not found")
        if task.get("kind") != KIND_TASK:
            raise ValueError("时间阻断只挂到任务上")
        st = from_iso(block.get("start"))
        en = from_iso(block.get("end"))
        if not st or not en:
            raise ValueError("阻断需要开始和结束时间")
        if en <= st:
            raise ValueError("阻断结束时间必须晚于开始时间")
        stamp = to_iso(datetime.now())
        sid = to_iso(st)
        eid_ = to_iso(en)
        with self._lock:
            if block.get("id"):
                bid = int(block["id"])
                n = self.conn.execute(
                    "UPDATE blocks SET task_id=?,start=?,end=?,updated=? WHERE id=?",
                    (tid, sid, eid_, stamp, bid)).rowcount
                if n == 0:
                    raise KeyError(f"block {bid} not found")
            else:
                cur = self.conn.execute(
                    "INSERT INTO blocks(task_id,start,end,created,updated) VALUES(?,?,?,?,?)",
                    (tid, sid, eid_, stamp, stamp))
                bid = int(cur.lastrowid)
            self.conn.commit()
        return bid

    def list_blocks(self, start: Optional[str] = None, end: Optional[str] = None,
                    task_id: Optional[int] = None,
                    include_done: bool = False) -> List[Dict[str, Any]]:
        """按时间段取阻断（与任务联查标题和状态）。"""
        sql = ("SELECT b.id,b.task_id,b.start,b.end,b.created,b.updated,"
               "e.title AS task_title,e.status AS task_status,e.priority AS task_priority "
               "FROM blocks b JOIN events e ON e.id=b.task_id WHERE 1=1")
        args: List[Any] = []
        if start:
            sql += " AND b.end>?"
            args.append(start)
        if end:
            sql += " AND b.start<?"
            args.append(end)
        if task_id is not None:
            sql += " AND b.task_id=?"
            args.append(int(task_id))
        if not include_done:
            sql += " AND e.status='pending'"
        sql += " ORDER BY b.start ASC, b.id ASC"
        with self._lock:
            rows = self.conn.execute(sql, args).fetchall()
        return [dict(r) for r in rows]

    def block_counts(self) -> Dict[int, int]:
        """每个待办任务已排了几段阻断。"""
        with self._lock:
            rows = self.conn.execute(
                "SELECT b.task_id,COUNT(*) FROM blocks b JOIN events e ON e.id=b.task_id "
                "WHERE e.status='pending' GROUP BY b.task_id").fetchall()
        return {int(r[0]): int(r[1]) for r in rows}

    def delete_block(self, bid: int) -> None:
        with self._lock:
            self.conn.execute("DELETE FROM blocks WHERE id=?", (int(bid),))
            self.conn.commit()

    def block_conflicts(self, start: str, end: str, exclude_id: Optional[int] = None
                        ) -> List[Dict[str, Any]]:
        """返回与 [start,end) 冲突的会议或阻断，供拖放校验。"""
        st = from_iso(start)
        en = from_iso(end)
        if not st or not en or en <= st:
            return []
        out: List[Dict[str, Any]] = []
        for b in self.list_blocks(start=start, end=end):
            if exclude_id is not None and int(b["id"]) == int(exclude_id):
                continue
            out.append({"type": "阻断", "id": b["id"], "title": b["task_title"],
                        "start": b["start"], "end": b["end"]})
        # 会议按实际占用时段判断；任务时间只是截止点，不算占用。
        # 回看 30 天，跨多日的长会议也能判到冲突。
        for ev in self.list_events(start=to_iso(st - timedelta(days=30)), end=end,
                                   kind=KIND_MEETING):
            if ev.get("status") == STATUS_CANCELLED or ev.get("all_day"):
                continue
            es = from_iso(ev.get("start"))
            ee = from_iso(ev.get("end")) or (es + timedelta(minutes=BLOCK_DEFAULT_MIN) if es else None)
            if es and ee and ranges_overlap(st, en, es, ee):
                out.append({"type": "会议", "id": ev["id"], "title": ev["title"],
                            "start": ev["start"], "end": ev.get("end")})
        return out

    def counts(self) -> Dict[str, int]:
        """导航计数：与列表视图同口径（不含已取消；今日/未来 7 天含已完成）。"""
        now = datetime.now()
        today0 = datetime.combine(date.today(), time(0, 0))
        today1 = today0 + timedelta(days=1)
        week0 = today0
        week1 = today0 + timedelta(days=7)
        out: Dict[str, int] = {}
        with self._lock:
            out["today"] = self.conn.execute(
                "SELECT COUNT(*) FROM events WHERE status<>'cancelled' AND start<? "
                "AND (CASE WHEN COALESCE(end,'')='' THEN start>=? ELSE end>? END)",
                (to_iso(today1), to_iso(today0), to_iso(today0))).fetchone()[0]
            out["week"] = self.conn.execute(
                "SELECT COUNT(*) FROM events WHERE status<>'cancelled' AND start<? "
                "AND (CASE WHEN COALESCE(end,'')='' THEN start>=? ELSE end>? END)",
                (to_iso(week1), to_iso(week0), to_iso(week0))).fetchone()[0]
            out["task"] = self.conn.execute(
                "SELECT COUNT(*) FROM events WHERE status='pending' AND kind='task'").fetchone()[0]
            # 与列表行同口径：过结束/截止时间未完成即逾期；进行中的会议不算逾期
            out["overdue"] = self.conn.execute(
                "SELECT COUNT(*) FROM events WHERE status='pending' "
                "AND COALESCE(NULLIF(end,''),start)<=?",
                (to_iso(now),)).fetchone()[0]
            out["done"] = self.conn.execute(
                "SELECT COUNT(*) FROM events WHERE status='done'").fetchone()[0]
            out["all"] = self.conn.execute(
                "SELECT COUNT(*) FROM events WHERE status<>'cancelled'").fetchone()[0]
        return out

    # -- 提醒计划 -----------------------------------------------------------
    def _rebuild_reminders(self, eid: int) -> None:
        # 只重建计划提醒；offset<0 是“稍后提醒”临时行，保留
        self.conn.execute("DELETE FROM reminders WHERE event_id=? AND state=0 AND offset>=0", (eid,))
        ev = self.conn.execute("SELECT * FROM events WHERE id=?", (eid,)).fetchone()
        if not ev or not ev["start"] or ev["status"] != STATUS_PENDING:
            return
        try:
            start = from_iso(ev["start"])
        except ValueError:
            return
        fired = {int(r[0]) for r in self.conn.execute(
            "SELECT offset FROM reminders WHERE event_id=? AND state=1", (eid,)).fetchall()}
        offsets = []
        for item in str(ev["remind"] or "").split(","):
            item = item.strip()
            if not item.isdigit():
                continue
            offset = int(item)
            if offset in offsets:
                continue
            offsets.append(offset)
        now = datetime.now()
        # 已经过去的档位不再补建：补建只会变成"错过的提醒"，而这类条目本来就在眼前
        floor = now - timedelta(minutes=REMIND_CATCHUP_MIN)
        lead_limit = skip_lead_minutes(ev["repeat"])
        for offset in offsets:
            # 提前量 ≥ 一个重复周期（如每日例会的“提前 1 天”）没有意义，且会和前一场撞车
            if lead_limit and offset >= lead_limit:
                continue
            fire = start - timedelta(minutes=offset)
            if fire < floor:
                continue
            # 已经弹过、且新时刻仍在过去窗口内的，不再补回，避免编辑后又弹一次
            if offset in fired and fire <= now:
                continue
            self.conn.execute(
                "INSERT INTO reminders(event_id,fire_at,offset,state) VALUES(?,?,?,0)",
                (eid, to_iso(fire), offset))

    def drop_redundant_reminders(self) -> int:
        """清掉重复日程里超出周期的待发提醒（历史数据已生成的“每日 + 提前 1 天”）。"""
        total = 0
        with self._lock:
            for repeat, limit in REPEAT_PERIOD_MIN.items():
                cur = self.conn.execute(
                    "DELETE FROM reminders WHERE state=0 AND offset>=? AND event_id IN "
                    "(SELECT id FROM events WHERE repeat=?)", (limit, repeat))
                total += cur.rowcount or 0
            self.conn.commit()
        return total

    def due_reminders(self, now: Optional[datetime] = None,
                      catchup_min: int = REMIND_CATCHUP_MIN,
                      keep_hours: int = REMIND_KEEP_HOURS) -> List[Dict[str, Any]]:
        """取出到点未弹、且在追补窗口内的提醒（同一事件只取最近一条）。

        超出窗口但仍在 keep_hours 内的提醒不再直接作废，交给 missed_reminders
        汇总提示；只有超过 keep_hours 的旧提醒才真正丢弃。
        """
        now = now or datetime.now()
        now_iso = to_iso(now)
        floor = to_iso(now - timedelta(minutes=catchup_min))
        expire = to_iso(now - timedelta(hours=max(1, keep_hours)))
        with self._lock:
            # 只清理超出保留期的旧提醒，窗口外的近期提醒留给"错过提醒"汇总
            self.conn.execute(
                "UPDATE reminders SET state=2 WHERE state=0 AND fire_at<?", (expire,))
            self.conn.commit()
            rows = self.conn.execute(
                "SELECT r.id AS rid, r.event_id, r.offset, r.fire_at, e.* FROM reminders r "
                "JOIN events e ON e.id=r.event_id "
                "WHERE r.state=0 AND r.fire_at<=? AND r.fire_at>=? AND e.status='pending' "
                "ORDER BY r.fire_at DESC", (now_iso, floor)).fetchall()
        seen, out = set(), []
        for r in rows:
            d = dict(r)
            if d["event_id"] in seen:
                continue
            seen.add(d["event_id"])
            out.append(d)
        return out

    def missed_reminders(self, now: Optional[datetime] = None,
                         catchup_min: int = REMIND_CATCHUP_MIN,
                         keep_hours: int = REMIND_KEEP_HOURS) -> List[Dict[str, Any]]:
        """取出错过弹窗窗口、但还在保留期内的提醒，标记为已处理后返回。

        典型场景是合盖休眠、关机或程序长时间未启动；界面层把它汇总成一条
        "错过 N 条提醒"提示，不再静默丢失。
        """
        now = now or datetime.now()
        floor = to_iso(now - timedelta(minutes=catchup_min))
        expire = to_iso(now - timedelta(hours=max(1, keep_hours)))
        with self._lock:
            rows = self.conn.execute(
                "SELECT r.id AS rid, r.event_id, r.offset, r.fire_at, e.* FROM reminders r "
                "JOIN events e ON e.id=r.event_id "
                "WHERE r.state=0 AND r.fire_at<? AND r.fire_at>=? AND e.status='pending' "
                "ORDER BY r.fire_at DESC", (floor, expire)).fetchall()
            if rows:
                self.conn.execute(
                    "UPDATE reminders SET state=2, fired_at=? "
                    "WHERE state=0 AND fire_at<? AND fire_at>=?",
                    (to_iso(now), floor, expire))
                self.conn.commit()
        seen, out = set(), []
        for r in rows:
            d = dict(r)
            if d["event_id"] in seen:
                continue
            seen.add(d["event_id"])
            out.append(d)
        return out

    def mark_reminder(self, rid: int, state: int = 1) -> None:
        """标记已弹；同一事件更早的待发提醒一并作废，避免重复弹窗。"""
        with self._lock:
            row = self.conn.execute("SELECT event_id, fire_at FROM reminders WHERE id=?", (rid,)).fetchone()
            self.conn.execute("UPDATE reminders SET state=?, fired_at=? WHERE id=?",
                              (state, to_iso(datetime.now()), rid))
            if row and state != 0:
                self.conn.execute(
                    "UPDATE reminders SET state=2 WHERE event_id=? AND state=0 AND id<>? AND fire_at<=?",
                    (row[0], rid, row[1]))
            self.conn.commit()

    def snooze(self, eid: int, minutes: int = 5) -> None:
        """稍后提醒：插一条自定义提醒（offset 记为 -分钟，便于区分）。"""
        with self._lock:
            self.conn.execute("UPDATE reminders SET state=2 WHERE event_id=? AND state=0", (eid,))
            fire = to_iso(datetime.now() + timedelta(minutes=minutes))
            self.conn.execute("INSERT INTO reminders(event_id,fire_at,offset,state) VALUES(?,?,?,0)",
                              (eid, fire, -minutes))
            self.conn.commit()
        return

    def upcoming_next(self, now: Optional[datetime] = None) -> Optional[Dict[str, Any]]:
        """下一条待触发提醒，用于状态栏。"""
        now = now or datetime.now()
        with self._lock:
            row = self.conn.execute(
                "SELECT r.fire_at, r.offset, e.title, e.start FROM reminders r JOIN events e ON e.id=r.event_id "
                "WHERE r.state=0 AND r.fire_at>=? AND e.status='pending' ORDER BY r.fire_at ASC LIMIT 1",
                (to_iso(now),)).fetchone()
        return dict(row) if row else None

    def backup_to(self, path: str) -> None:
        """用 SQLite 在线备份 API 做一致性备份，写入过程中调用也安全。

        先写同目录临时库，确认可读后再替换目标文件；这样备份中途失败
        不会破坏上一次已经生成的备份。
        """
        if not path:
            raise ValueError("备份路径不能为空。")
        src = os.path.abspath(self.path)
        target = os.path.abspath(path)
        try:
            same = os.path.samefile(self.path, path)
        except OSError:
            same = os.path.normcase(src) == os.path.normcase(target)
        if same:
            raise ValueError("不能备份到当前正在使用的数据库，请换一个文件名。")
        folder = os.path.dirname(target) or os.curdir
        os.makedirs(folder, exist_ok=True)
        fd, tmp = tempfile.mkstemp(prefix=".sched_bak_", suffix=".db.tmp", dir=folder)
        os.close(fd)
        try:
            with self._lock:
                dst = sqlite3.connect(tmp)
                try:
                    self.conn.backup(dst)
                finally:
                    dst.close()
            chk = sqlite3.connect(tmp)
            try:
                row = chk.execute("PRAGMA quick_check").fetchone()
                if not row or row[0] != "ok":
                    raise ValueError("备份校验失败：生成的数据库不完整")
            finally:
                chk.close()
            os.replace(tmp, target)
        finally:
            if os.path.exists(tmp):
                try:
                    os.remove(tmp)
                except OSError:
                    pass

    def close(self) -> None:
        with self._lock:
            self.conn.close()


# ---------------------------------------------------------------------------
# .ics 解析
# ---------------------------------------------------------------------------

# 时区表：(标准偏移分钟, 夏令时规则)。规则 "us"/"eu" 表示按当地规则拨快 1 小时，
# 空串表示全年固定偏移。优先用 zoneinfo（需 tzdata），缺失时回退到本表。
WINDOWS_TZ = {
    "china standard time": (480, ""), "singapore standard time": (480, ""),
    "taipei standard time": (480, ""),
    "tokyo standard time": (540, ""), "korea standard time": (540, ""),
    "india standard time": (330, ""),
    "w. europe standard time": (60, "eu"), "gmt standard time": (0, "eu"),
    "central europe standard time": (60, "eu"), "romance standard time": (60, "eu"),
    "central european standard time": (60, "eu"), "utc": (0, ""),
    "eastern standard time": (-300, "us"), "central standard time": (-360, "us"),
    "mountain standard time": (-420, "us"), "pacific standard time": (-480, "us"),
    "w. central africa standard time": (60, ""),
    "nigeria standard time": (60, ""), "south africa standard time": (120, ""),
    "arabian standard time": (240, ""), "russian standard time": (180, ""),
    "moscow standard time": (180, ""),
    # 常见但原先缺表的名字（孟加拉、中亚、南亚、东南亚等）
    "bangladesh standard time": (360, ""),
    "west asia standard time": (300, ""),
    "central asia standard time": (300, ""),  # 哈萨克斯坦 2024 起统一 UTC+5
    "nepal standard time": (345, ""),
    "sri lanka standard time": (330, ""),
    "pakistan standard time": (300, ""),
    "turkey standard time": (180, ""),
    "israel standard time": (120, ""),
    "arab standard time": (180, ""),
    "malay peninsula standard time": (480, ""),
    "myanmar standard time": (390, ""),
    "se asia standard time": (420, ""),
    "iran standard time": (210, ""),
    "georgian standard time": (240, ""),
    "azerbaijan standard time": (240, ""),
    "atlantic standard time": (-240, "us"),
    "newfoundland standard time": (-210, "us"),
    "brazil standard time": (-180, ""),
    "sa pacific standard time": (-240, ""),
    "aus eastern standard time": (600, ""),
    "aus central w. standard time": (570, ""),
    "new zealand standard time": (720, ""),
    "west pacific standard time": (600, ""),
    "fiji standard time": (720, ""),
    "tonga standard time": (780, ""),
    "vladivostok standard time": (600, ""),
    "magadan standard time": (660, ""),
    "sakhalin standard time": (660, ""),
    "yakutsk standard time": (540, ""),
    "irkutsk standard time": (480, ""),
    "krasnoyarsk standard time": (420, ""),
    "n. central asia standard time": (420, ""),
    "kamchatka standard time": (720, ""),
}
# Windows 名 → IANA 名：有 tzdata 时按 IANA 库精确换算（含夏令时），
# 没有 tzdata 时退回上面的固定偏移表。
WINDOWS_TZ_TO_IANA = {
    "china standard time": "Asia/Shanghai",
    "singapore standard time": "Asia/Singapore",
    "taipei standard time": "Asia/Taipei",
    "tokyo standard time": "Asia/Tokyo",
    "korea standard time": "Asia/Seoul",
    "india standard time": "Asia/Kolkata",
    "bangladesh standard time": "Asia/Dhaka",
    "west asia standard time": "Asia/Tashkent",
    "central asia standard time": "Asia/Almaty",
    "nepal standard time": "Asia/Kathmandu",
    "sri lanka standard time": "Asia/Colombo",
    "pakistan standard time": "Asia/Karachi",
    "turkey standard time": "Europe/Istanbul",
    "israel standard time": "Asia/Jerusalem",
    "arab standard time": "Asia/Riyadh",
    "arabian standard time": "Asia/Dubai",
    "malay peninsula standard time": "Asia/Kuala_Lumpur",
    "myanmar standard time": "Asia/Yangon",
    "se asia standard time": "Asia/Bangkok",
    "iran standard time": "Asia/Tehran",
    "georgian standard time": "Asia/Tbilisi",
    "azerbaijan standard time": "Asia/Baku",
    "w. central africa standard time": "Africa/Lagos",
    "nigeria standard time": "Africa/Lagos",
    "south africa standard time": "Africa/Johannesburg",
    "eastern standard time": "America/New_York",
    "central standard time": "America/Chicago",
    "mountain standard time": "America/Denver",
    "pacific standard time": "America/Los_Angeles",
    "atlantic standard time": "America/Halifax",
    "newfoundland standard time": "America/St_Johns",
    "brazil standard time": "America/Sao_Paulo",
    "sa pacific standard time": "America/Santiago",
    "aus eastern standard time": "Australia/Sydney",
    "aus central w. standard time": "Australia/Adelaide",
    "new zealand standard time": "Pacific/Auckland",
    "west pacific standard time": "Pacific/Port_Moresby",
    "fiji standard time": "Pacific/Fiji",
    "tonga standard time": "Pacific/Tongatapu",
    "vladivostok standard time": "Asia/Vladivostok",
    "magadan standard time": "Asia/Magadan",
    "sakhalin standard time": "Asia/Sakhalin",
    "yakutsk standard time": "Asia/Yakutsk",
    "irkutsk standard time": "Asia/Irkutsk",
    "krasnoyarsk standard time": "Asia/Krasnoyarsk",
    "n. central asia standard time": "Asia/Novosibirsk",
    "kamchatka standard time": "Asia/Kamchatka",
    "w. europe standard time": "Europe/Berlin",
    "gmt standard time": "Europe/London",
    "central europe standard time": "Europe/Budapest",
    "romance standard time": "Europe/Paris",
    "central european standard time": "Europe/Budapest",
    "russian standard time": "Europe/Moscow",
    "moscow standard time": "Europe/Moscow",
}
# 常见 IANA 名 → 同一套规则（Outlook/Google 导出常用，无 tzdata 时兜底）
IANA_TZ = {
    "america/new_york": (-300, "us"), "america/toronto": (-300, "us"),
    "america/chicago": (-360, "us"), "america/denver": (-420, "us"),
    "america/los_angeles": (-480, "us"), "america/mexico_city": (-360, ""),
    "europe/london": (0, "eu"), "europe/paris": (60, "eu"), "europe/berlin": (60, "eu"),
    "europe/rome": (60, "eu"), "europe/madrid": (60, "eu"), "europe/amsterdam": (60, "eu"),
    "europe/moscow": (180, ""),
    "asia/shanghai": (480, ""), "asia/singapore": (480, ""), "asia/taipei": (480, ""),
    "asia/hong_kong": (480, ""), "asia/tokyo": (540, ""), "asia/seoul": (540, ""),
    "asia/kolkata": (330, ""), "asia/dubai": (240, ""),
    "asia/almaty": (300, ""), "asia/astana": (300, ""),
    "asia/dhaka": (360, ""), "asia/tashkent": (300, ""),
    "asia/kathmandu": (345, ""), "asia/karachi": (300, ""),
    "asia/colombo": (330, ""), "asia/yangon": (390, ""),
    "asia/bangkok": (420, ""), "asia/kuala_lumpur": (480, ""),
    "asia/jerusalem": (120, ""), "asia/riyadh": (180, ""),
    "africa/lagos": (60, ""), "africa/johannesburg": (120, ""), "utc": (0, ""),
}


def _tz_offset_from_name(tzid: str) -> Optional[int]:
    """从 TZID 文本里的 UTC/GMT±HH:MM 取偏移，兜住 Outlook 长名。"""
    m = re.search(r"(?:UTC|GMT)\s*([+\-−])\s*(\d{1,2})\s*(?::\s*(\d{1,2}))?",
                  tzid or "", re.IGNORECASE)
    if not m:
        return None
    sign = -1 if m.group(1) in ("-", "−") else 1
    hours = int(m.group(2))
    minutes = int(m.group(3) or 0)
    if hours > 14 or minutes > 59:
        return None
    return sign * (hours * 60 + minutes)


def _nth_weekday(y: int, m: int, wd: int, n: int) -> date:
    """某月第 n 个星期 wd（周一=0）。"""
    first = date(y, m, 1)
    return first + timedelta(days=(wd - first.weekday()) % 7 + 7 * (n - 1))


def _last_weekday(y: int, m: int, wd: int) -> date:
    last = date(y, m, calendar.monthrange(y, m)[1])
    return last - timedelta(days=(last.weekday() - wd) % 7)


def _dst_active(dt: datetime, base: int, rule: str) -> bool:
    """按事件当地的墙钟时间判断是否处于夏令时。

    美国：3 月第 2 个周日 02:00 起、11 月第 1 个周日 02:00 止；
    欧盟：3/10 月最后一个周日 01:00 UTC 切换，换算成当地墙钟比较。
    仅在切换那一小时内可能差一档，其余日期准确。
    """
    if rule == "us":
        start = datetime.combine(_nth_weekday(dt.year, 3, 6, 2), time(2, 0))
        end = datetime.combine(_nth_weekday(dt.year, 11, 6, 1), time(2, 0))
        return start <= dt < end
    if rule == "eu":
        # 欧盟在 3/10 月最后一个周日 01:00 UTC 切换；加上标准偏移才是当地墙钟。
        s = datetime.combine(_last_weekday(dt.year, 3, 6), time(1, 0)) + timedelta(minutes=base)
        e = datetime.combine(_last_weekday(dt.year, 10, 6), time(1, 0)) + timedelta(minutes=base)
        return s <= dt < e
    return False


def _tz_offset_at(tzid: Optional[str], dt: datetime) -> Optional[int]:
    """事件时刻 dt 在时区 tzid 下的 UTC 偏移（分钟），正确处理夏令时。"""
    if not tzid:
        return None
    clean = tzid.strip().strip('"')
    key = clean.lower()
    # 1) 直接是 IANA 名，或 Windows 名映射到 IANA 名：用 tzdata 精确换算
    names = [clean]
    mapped = WINDOWS_TZ_TO_IANA.get(key)
    if mapped and mapped != clean:
        names.append(mapped)
    for name in names:
        try:
            from zoneinfo import ZoneInfo
            off = dt.replace(tzinfo=ZoneInfo(name)).utcoffset()
            if off is not None:
                return int(off.total_seconds() // 60)
        except Exception:
            continue
    # 2) 内置固定偏移表（无 tzdata 时兜底）
    spec = WINDOWS_TZ.get(key) or IANA_TZ.get(key)
    if spec is not None:
        base, rule = spec
        return base + (60 if _dst_active(dt, base, rule) else 0)
    # 3) Outlook 长名里的 (UTC+08:00) / UTC+5:30
    return _tz_offset_from_name(clean)


def _ics_unfold(text: str) -> List[str]:
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    text = re.sub(r"\n[ \t]", "", text)  # RFC5545 折行
    # 少数导出器在协议中间硬换行（https:/\n/...），先把协议接回再分行
    text = re.sub(r"(https?)\s*:\s*/\s*/\s*", r"\1://", text, flags=re.IGNORECASE)
    return text.split("\n")


def _split_head_value(line: str) -> Optional[tuple]:
    """按第一个引号外的冒号切分，参数值里的冒号（如 TZID="(UTC+08:00)…"）不误切。"""
    quoted = False
    for i, ch in enumerate(line):
        if ch == '"':
            quoted = not quoted
        elif ch == ":" and not quoted:
            return line[:i], line[i + 1:]
    return None


def _ics_parse_prop(line: str):
    """'DTSTART;TZID=China Standard Time:20261120T140000' -> (name, params, value)"""
    split = _split_head_value(line)
    if not split:
        return None
    head, value = split
    bits = head.split(";")
    name = bits[0].upper()
    params = {}
    for b in bits[1:]:
        if "=" in b:
            k, v = b.split("=", 1)
            params[k.upper()] = v.strip().strip('"')
        elif b:
            params[b.upper()] = ""
    if params.get("ENCODING", "").upper() == "QUOTED-PRINTABLE":
        charset = params.get("CHARSET", "utf-8") or "utf-8"
        try:
            value = quopri.decodestring(value.encode("latin-1", "ignore")).decode(charset, "replace")
        except Exception:
            pass
    return name, params, value.strip()


def _ics_dt(value: str, params: Dict[str, str],
            unknown_tz: Optional[List[str]] = None) -> Optional[datetime]:
    vtype = params.get("VALUE", "").upper()
    s = value.strip()
    if not s:
        return None
    if vtype == "DATE" or re.fullmatch(r"\d{8}", s):
        try:
            return datetime.strptime(s[:8], "%Y%m%d")
        except ValueError:
            return None
    utc = s.endswith("Z")
    s2 = s[:-1] if utc else s
    fmts = ["%Y%m%dT%H%M%S", "%Y%m%dT%H%M"]
    dt = None
    for f in fmts:
        try:
            dt = datetime.strptime(s2, f)
            break
        except ValueError:
            continue
    if dt is None:
        return None
    if utc:
        return dt.replace(tzinfo=timezone.utc).astimezone().replace(tzinfo=None)
    tzid = params.get("TZID")
    off = _tz_offset_at(tzid, dt)
    if off is not None:
        # 偏移按事件时刻取（含夏令时），再换算到本机时间
        return dt.replace(tzinfo=timezone(timedelta(minutes=off))).astimezone().replace(tzinfo=None)
    if tzid and unknown_tz is not None:
        unknown_tz.append(tzid)
    return dt


def _ics_unescape(s: str) -> str:
    table = {"n": "\n", "N": "\n", ",": ",", ";": ";", "\\": "\\"}
    return re.sub(r"\\(.)", lambda m: table.get(m.group(1), m.group(0)), s)


# 会议链接：不同日历客户端放在不同属性里，统一抽出来
_URL_RE = re.compile(r"https?://[^\s<>\"'（）【】《》，。；]+", re.IGNORECASE)
_LINK_RE = re.compile(r"https?://[^\s\x00-\x1f\x7f]+", re.IGNORECASE)
_MEET_HINTS = ("zoom", "teams", "meet.google", "webex", "feishu", "larksuite", "lark",
               "tencent", "dingtalk", "skype", "gotomeeting", "bluejeans", "whereby",
               "onemeeting", "voov", "vc.", "meeting", "conference", "join")


def clean_link(url: Any) -> str:
    """只接受单行 http(s) 链接；换行或控制字符会破坏 ICS 属性结构。"""
    text = str(url or "").strip()
    return text if _LINK_RE.fullmatch(text) else ""


def _clean_url(u: str) -> str:
    u = (u or "").strip().strip("<>\"'()（）[]【】《》 \t")
    u = u.replace("&amp;", "&").replace("&nbsp;", "")
    u = u.rstrip(".,;:!?，。；：、）】》")
    return re.sub(r"[^\x21-\x7e]+$", "", u)


def _url_score(u: str) -> int:
    """按主机名和路径词边界打分，避免 joinery / clark 这类子串误命中。"""
    p = urlparse(u or "")
    host = (p.netloc or "").lower().split(":")[0]
    rest = f"{p.path}?{p.query}".lower()
    hosts = ("teams.microsoft.com", "teams.live.com", "zoom.us", "meet.google.com",
             "webex.com", "feishu.cn", "larksuite.com", "tencent.com", "dingtalk.com",
             "skype.com", "gotomeeting.com", "bluejeans.com", "whereby.com",
             "onemeeting.com", "voovmeeting.com")
    score = 0
    for h in hosts:
        if host == h or host.endswith("." + h):
            score += 4
    if re.search(r"(?<![a-z0-9])(join|meeting|conference|teams|zoom|webex)(?![a-z0-9])",
                 host + rest):
        score += 2
    return score


def _best_url(text: str, require_hint: bool = False) -> str:
    # iCalendar 的换行是字面 "\n"，先还原，避免把后文粘进链接
    text = (text or "").replace("\\n", "\n").replace("\\N", "\n")
    # 有的导出把 "https://" 折在协议中间（https:/\n/...），先接回协议
    text = re.sub(r"(https?)\s*:\s*/\s*/\s*", r"\1://", text, flags=re.IGNORECASE)
    cands = [_clean_url(m.group(0)) for m in _URL_RE.finditer(text)]
    cands = [c for c in cands if c]
    if not cands:
        return ""
    best = max(cands, key=_url_score)
    if require_hint and _url_score(best) == 0:
        return ""
    return best


def _prop_pairs(props: Dict[str, Any], name: str) -> List[Any]:
    v = props.get(name)
    if not v:
        return []
    if isinstance(v, list):
        return [x if isinstance(x, tuple) else (x, {}) for x in v]
    return [v]


def _ics_link(props: Dict[str, Any], loc: str, desc: str) -> str:
    for name in ("CONFERENCE", "X-GOOGLE-CONFERENCE", "X-MICROSOFT-SKYPETEAMSMEETINGURL",
                 "X-MICROSOFT-ONLINEMEETINGEXTERNALLINK", "URL"):
        for val, _params in _prop_pairs(props, name):
            u = _best_url(val)
            if u:
                return u
    u = _best_url(loc, require_hint=True)
    if u:
        return u
    # Outlook 常把会议正文塞进 X-ALT-DESC 等扩展属性，逐个扫一遍
    for name in props:
        if not name.startswith("X-"):
            continue
        for val, _params in _prop_pairs(props, name):
            u = _best_url(val)
            if u and _url_score(u) > 0:
                return u
    return _best_url(desc, require_hint=True)


def event_link(ev: Dict[str, Any]) -> str:
    """取事件的可打开链接；旧数据没存 link 时，从地点/备注兜底提取。"""
    link = (ev.get("link") or "").strip()
    if link:
        return link
    link = _best_url(ev.get("location") or "", require_hint=True)
    if link:
        return link
    return _best_url(ev.get("note") or "", require_hint=True)


def link_is_meeting(url: str) -> bool:
    """链接是否指向已知会议平台；用于决定按钮文案（加入会议 / 打开链接）。"""
    return _url_score(url) >= 4


# 会议平台表：品牌词 → 会议号长度 → 凭会议号入会的地址
#   uri   = 客户端协议（装了客户端才能真正入会）
#   web   = 能直接用会议号打开的网页
#   page  = 只能复制会议号、到平台页面粘贴时的落地页
#   hint  = 复制会议号后该怎么入会（弹窗里告诉用户）
#   bare  = 允许“裸加速”识别（正文没写平台也按分组数字认号），只给品牌感强的平台开
_MEETING_PLATFORMS: tuple = (
    {
        "key": "tencent",
        "name": "腾讯会议",
        "mark": r"腾讯会议|wemeet|tencent\s*meeting",
        "len": (9, 11),
        "uri": "wemeet://page/inmeeting?meeting_code={code}",
        "app": "wemeet",
        "web": "",
        "page": "https://meeting.tencent.com/",
        "hint": "在打开的腾讯会议页面点“加入会议”，粘贴会议号即可。",
    },
    {
        "key": "zoom",
        "name": "Zoom",
        "mark": r"(?<![a-z])zoom(?![a-z])",
        "len": (9, 11),
        "uri": "zoommtg://zoom.us/join?action=join&confno={code}",
        "app": "zoommtg",
        "web": "https://zoom.us/j/{code}",
        "page": "https://zoom.us/join",
        "hint": "在打开的网页里输入会议号（有密码的连密码一起填）即可入会。",
    },
    {
        "key": "feishu",
        "name": "飞书会议",
        "mark": r"飞书|lark|feishu",
        "len": (9, 9),
        "uri": "",
        "app": "",
        "web": "https://vc.feishu.cn/j/{code}",
        "web_lark": "https://vc.larksuite.com/j/{code}",
        "page": "https://vc.feishu.cn/",
        "hint": "在打开的飞书加入页里点“加入”即可（可能要登录或访客验证）。",
    },
    {
        "key": "dingtalk",
        "name": "钉钉会议",
        "mark": r"钉钉|dingtalk",
        "len": (9, 12),
        "uri": "",
        "app": "",
        "web": "",
        "page": "https://meeting.dingtalk.com/",
        "hint": "在打开的“加入钉钉会议”页面输入会议号，或到钉钉客户端“加入会议”里粘贴。",
    },
    {
        "key": "teams",
        "name": "Microsoft Teams",
        "mark": r"teams|微软",
        "len": (9, 16),
        "uri": "",
        "app": "",
        "web": "https://teams.microsoft.com/meet/{code}",
        "page": "https://www.microsoft.com/en-us/microsoft-teams/join-a-meeting",
        "hint": "已打开 Teams 入会页：点“Continue on this browser”用浏览器入会，"
                "或点“Join on the Teams app”交给客户端。若提示会议不存在，核对会议 ID 是否少抄/多抄了数字。",
        "bare": False,
    },
    {
        "key": "webex",
        "name": "Webex",
        "mark": r"webex",
        "len": (9, 11),
        "uri": "",
        "app": "",
        "web": "",
        "page": "https://www.webex.com/",
        "hint": "在打开的 Webex 页面输入会议号即可加入。",
    },
    {
        "key": "huawei",
        "name": "华为云会议",
        "mark": r"华为云会议|welink|huawei\s*meeting",
        "len": (9, 11),
        "uri": "",
        "app": "",
        "web": "https://meeting.huaweicloud.com/#/j/{code}",
        "page": "https://meeting.huaweicloud.com/",
        "hint": "在打开的华为云会议页面输入会议号即可加入。",
    },
)
_PLATFORM_BY_KEY = {p["key"]: p for p in _MEETING_PLATFORMS}
_OTHER_MEETING_MARK = re.compile(r"钉钉|dingtalk|飞书|lark|zoom|teams|webex|welink", re.I)

# 只认“会议号/Meeting ID”这类字样本身，号由后面的 _CODE_RUN 逐段取，
# 这样 360 341 289 096 133（Teams 新式 15 位 ID）这种多分组长号不会被截断。
_CODE_MARK = re.compile(
    r"(?:腾讯会议号?|tencent\s*meeting|wemeet|zoom|飞书|lark|钉钉|dingtalk|webex|"
    r"华为云会议|welink|会议\s*(?:号|号码|id)|meeting\s*(?:id|no\.?|number|code)|入会口令)"
    r"\s*(?:为|是)?\s*[:：=]?\s*#?\s*", re.I)
# 一个“数字跑”：允许空格/短横分组，最多 6 段（Teams 长号是 5~6 段）
_CODE_RUN = re.compile(r"(?<![\d\-])(\d{1,5}(?:[ \-]?\d{1,6}){0,5})(?![\d\-])")
# 会议密码/Passcode：Zoom 用“密码 / Passcode”，Teams 用“Passcode / 会议密码”
_PWD_MARK = re.compile(
    r"(?:密码|入会密码|会议密码|passcode|password|pwd)\s*(?:为|是)?\s*[:：=]?\s*"
    r"([A-Za-z0-9@._\-]{3,20})", re.I)


def meeting_platform(*texts: Any) -> Dict[str, Any]:
    """认出通知里写的是哪个会议平台；认不出返回 {}。"""
    blob = "\n".join(str(t) for t in texts if t)
    if not blob:
        return {}
    for p in _MEETING_PLATFORMS:
        if re.search(p["mark"], blob, re.I):
            return p
    # 没写平台名，但出现“会议 ID + 12~16 位长号”：只有 Teams 用这么长的会议号
    if re.search(r"(?:meeting\s*id|会议\s*(?:id|编号))\s*[:：=]?", blob, re.I):
        for m in _CODE_RUN.finditer(blob):
            if 12 <= len(re.sub(r"\D", "", m.group(1))) <= 16:
                return _PLATFORM_BY_KEY["teams"]
    return {}


def _run_candidates(raw: str) -> List[str]:
    """把一个数字跑拆成候选：整段 + 相邻分段拼接（"876 543 210 123456" 也能取出 9 位号）。"""
    groups = [g for g in re.split(r"[ \-]", raw.strip()) if g]
    out: List[str] = []
    whole = "".join(groups)
    if whole:
        out.append(whole)
    n = len(groups)
    for i in range(n):
        acc = ""
        for j in range(i, min(n, i + 6)):
            acc += groups[j]
            out.append(acc)
    return out


def _looks_like_datetime(raw: str) -> bool:
    """日期/时间（2026-12-22 10:00、2026/12/22、10:00）不是会议号。"""
    s = raw.strip()
    if re.search(r"\d{4}[-/]\d{1,2}(?:[-/]\d{1,2})?(?:\s+\d{1,2}[:：]\d{2})?", s):
        return True
    return bool(re.fullmatch(r"\d{1,2}[:：]\d{2}(?::\d{2})?", s))


def _best_cand(raw: str, lo: int, hi: int) -> str:
    if _looks_like_datetime(raw):
        return ""
    best = ""
    for cand in _run_candidates(raw):
        if lo <= len(cand) <= hi and len(cand) > len(best):
            best = cand
    return best


def _best_in_runs(text: str, lo: int, hi: int) -> str:
    """在文本里按出现顺序找第一个长度合适的会议号，同一段优先取最长。"""
    for m in _CODE_RUN.finditer(text):
        best = _best_cand(m.group(1), lo, hi)
        if best:
            return best
    return ""


def _code_directly_after(tail: str, lo: int, hi: int) -> str:
    """只取紧跟在“会议号/平台名”后面的数字，避免跳过文字把日期、电话误当会议号。"""
    s = tail.lstrip(" \t\r\n:：=-#（(【[")
    m = _CODE_RUN.match(s)
    if not m:
        return ""
    return _best_cand(m.group(1), lo, hi)


def _pick_code(blob: str, lo: int, hi: int, allow_bare: bool = True) -> str:
    for m in _CODE_MARK.finditer(blob):
        head = blob[max(0, m.start() - 8):m.start()]
        if re.search(r"电话|音频|拨入|dial|phone|toll", head, re.I):
            continue          # 电话会议 ID / 拨入号码不是入会会议号
        code = _code_directly_after(blob[m.end():], lo, hi)
        if code:
            return code
    if not allow_bare:
        return ""
    return _best_in_runs(blob, lo, hi)


def meeting_code(*texts: Any, platform: Optional[Dict[str, Any]] = None,
                 allow_bare: Optional[bool] = None) -> str:
    """按平台认会议号（长度不符的候选丢弃）。"""
    blob = "\n".join(str(t) for t in texts if t)
    if not blob:
        return ""
    pf = platform or {}
    lo, hi = pf.get("len", (9, 11))
    if allow_bare is None:
        allow_bare = pf.get("bare", True)
    return _pick_code(blob, lo, hi, allow_bare=allow_bare)


def meeting_passcode(*texts: Any) -> str:
    """会议密码 / Passcode（Zoom、Teams 常见），认不出返回空串。"""
    blob = "\n".join(str(t) for t in texts if t)
    if not blob:
        return ""
    for m in _PWD_MARK.finditer(blob):
        pwd = m.group(1).strip(".-")
        if len(pwd) >= 3:
            return pwd
    return ""


def tencent_meeting_code(*texts: Any) -> str:
    """兼容旧调用：只认腾讯会议号；正文写着别的平台就不要抢它的号。"""
    blob = "\n".join(str(t) for t in texts if t)
    if not blob:
        return ""
    brand = bool(re.search(_PLATFORM_BY_KEY["tencent"]["mark"], blob, re.I))
    if not brand and _OTHER_MEETING_MARK.search(blob):
        return ""
    return meeting_code(blob, platform=_PLATFORM_BY_KEY["tencent"], allow_bare=brand)


def code_text(code: str, platform_key: str = "tencent") -> str:
    """会议号按邀请里的习惯分组显示：腾讯 317-909-134，其它 987 654 321。"""
    c = re.sub(r"\D", "", code or "")
    if len(c) <= 3:
        return c
    if platform_key == "tencent":
        return f"{c[:3]}-{c[3:6]}-{c[6:]}"
    return " ".join(c[i:i + 3] for i in range(0, len(c), 3))


def tencent_code_text(code: str) -> str:
    """兼容旧调用。"""
    return code_text(code, "tencent")


def tencent_join_uri(code: str) -> str:
    """腾讯会议客户端协议，带会议号即可直接入会。"""
    return "wemeet://page/inmeeting?meeting_code=" + re.sub(r"\D", "", code or "")


def _norm_teams_code(code: str) -> str:
    """Teams 会议 ID 最长 15 位（常见 12 位、15 位，按三位分组）。

    16 位基本只可能是复制时多带了末位数字，按前 15 位处理；其余原样返回。
    """
    c = re.sub(r"\D", "", code or "")
    if len(c) == 16:
        return c[:15]
    return c


def join_target(ev: Dict[str, Any]) -> Dict[str, Any]:
    """会议入口：优先 http(s) 链接，其次各平台会议号；{} 表示没有可用入口。

    返回 {url, app, code, pwd, platform, web, page, hint}：
      url      打开的地址（可能是客户端协议）
      app      需要的协议名，空表示是普通网页
      code     会议号（纯数字）
      pwd      会议密码/Passcode（可能为空）
      platform 平台显示名（腾讯会议 / Zoom / 飞书会议 …）
      web      协议不可用时用会议号直接打开的网页
      page     只能复制会议号时打开的平台落地页
      hint     复制会议号后怎么入会
    """
    link = event_link(ev)
    if link:
        return {"url": link, "app": "", "code": "", "pwd": "", "platform": "",
                "web": "", "page": "", "hint": ""}
    texts = (ev.get("location"), ev.get("note"), ev.get("title"))
    pf = meeting_platform(*texts)
    if not pf:
        return {}
    code = meeting_code(*texts, platform=pf)
    if not code:
        return {}
    pwd = meeting_passcode(*texts) if pf["key"] in ("zoom", "teams") else ""
    if pf["key"] == "teams":
        code = _norm_teams_code(code)
    web = pf.get("web") or ""
    if pf["key"] == "feishu":
        blob = "\n".join(str(t) for t in texts if t)
        if re.search(r"lark|larksuite", blob, re.I):
            web = pf.get("web_lark") or web
    uri = (pf.get("uri") or "").format(code=code)
    if uri and pwd and pf["key"] == "zoom":
        uri += "&pwd=" + quote(pwd, safe="")
    web_url = web.format(code=code) if web else ""
    if web_url and pwd:
        # Zoom 网页用 ?pwd=，Teams 新式链接用 ?p=，都是官方邀请里的写法
        pwd_key = "p" if pf["key"] == "teams" else "pwd"
        web_url += ("&" if "?" in web_url else "?") + pwd_key + "=" + quote(pwd, safe="")
    return {
        "url": uri,
        "app": pf.get("app") or "",
        "code": code,
        "pwd": pwd,
        "key": pf["key"],
        "platform": pf["name"],
        "web": web_url,
        "page": pf.get("page") or "",
        "hint": pf.get("hint") or "",
    }


# 会议日程的来源链接域名 → 桌面客户端协议（有对应客户端时才推荐“用客户端打开”）
_LINK_APP = (
    (("teams.microsoft.com", "teams.live.com"), "msteams", "Microsoft Teams"),
    (("meeting.dingtalk.com", "meeting.dingtalk.io"), "dingtalk", "钉钉会议"),
    (("zoom.us", "zoom.com.cn"), "zoommtg", "Zoom"),
)


def _is_tencent_meeting_link(url: str) -> bool:
    """是否腾讯会议官网的会议链接（meeting.tencent.com / meeting.qq.com）。"""
    try:
        host = (urlparse(url).netloc or "").lower().split(":")[0]
    except ValueError:
        return False
    return host in ("meeting.tencent.com", "meeting.qq.com") or \
        host.endswith(".meeting.tencent.com") or host.endswith(".meeting.qq.com")


def _link_tencent_code(ev: Dict[str, Any], link: str) -> str:
    """腾讯会议链接日程：从备注/地点/标题（或 /j/号 形式的链接）里取会议号，取不到返回空串。"""
    pf = _PLATFORM_BY_KEY["tencent"]
    # 这里只认明确写了“腾讯会议/会议号”的数字或 /j/号 路径，不让手机号、日期等裸数字误判成会议号
    code = meeting_code(ev.get("location"), ev.get("note"), ev.get("title"),
                        platform=pf, allow_bare=False)
    if not code:
        try:
            path = urlparse(link).path or ""
        except ValueError:
            path = ""
        m = re.search(r"/(?:j|join)/(\d{9,11})(?:$|[/?#])", path)
        if m:
            code = m.group(1)
    return code


def link_app_hint(url: str) -> Dict[str, str]:
    """会议链接对应的客户端：返回 {app, platform}，不认识返回 {}。

    Teams 链接的“客户端”方式由界面层 app_url_for() 转成客户端可入会的链接：
    经典 /l/meetup-join/… 用 msteams://；新式 /meet/<会议号> 用与浏览器 launcher
    相同的 web+msteams:/meet/… 入会链接（带 anon=true 等参数），两者都直接进入
    Teams 客户端“会议加入”页。是否真的装了客户端由界面层按协议检测过滤。
    """
    try:
        p = urlparse(url)
        host = (p.netloc or "").lower().split(":")[0]
    except ValueError:
        return {}
    for domains, app, name in _LINK_APP:
        for d in domains:
            if host == d or host.endswith("." + d):
                return {"app": app, "platform": name}
    return {}


def join_modes(ev: Dict[str, Any]) -> Dict[str, Any]:
    """一条日程的全部入会方式，按推荐顺序排列。

    返回 {platform, code, pwd, key, hint, modes}；modes 每项：
      key    link / app / web / browser / copy
      label  按钮文案
      url    要打开的地址（copy 方式为空）
      app    需要检测的客户端协议名（无则空）
      copy   要复制的会议号（无则空）
      primary 是否首选

    模式覆盖：邀请原链接、客户端协议直达、会议号拼网页、强制浏览器打开、复制会议号。
    """
    t = join_target(ev)
    if not t:
        return {}
    modes: List[Dict[str, Any]] = []
    link = event_link(ev)
    if link:
        app_info = link_app_hint(link)
        name = app_info.get("platform") or "会议客户端"
        # 主按钮“加入会议”本身就是“装了客户端优先客户端、没装/失败退回浏览器”，
        # 不再单独给重复的“客户端”按钮，只保留强制走网页的“浏览器加入”方式。
        # 腾讯会议 dm 链接本身不带会议号，但邀请备注里常有“#腾讯会议:317-909-134”：
        # 取到号且装了客户端时，主按钮直接用 wemeet:// 打开客户端入会，否则走原链接。
        mode: Dict[str, Any] = {"key": "link", "label": "加入会议", "url": link, "app": "",
                                "copy": "", "primary": True}
        if _is_tencent_meeting_link(link):
            tcode = _link_tencent_code(ev, link)
            if tcode:
                mode["app"] = "wemeet"
                mode["app_url"] = tencent_join_uri(tcode)
        modes.append(mode)
        modes.append({"key": "browser", "label": "浏览器加入", "url": link, "app": "",
                      "copy": "", "primary": False})
        return {"platform": t.get("platform") or name, "code": "", "pwd": "", "key": "",
                "hint": "", "page": "", "modes": modes}

    name = t.get("platform") or "会议"
    if t.get("url"):     # 客户端协议直达
        modes.append({"key": "app", "label": "客户端", "url": t["url"],
                      "app": t.get("app") or "", "copy": "", "primary": True})
    if t.get("web"):     # 会议号拼出来的网页入会
        if (t.get("key") or "") == "teams":
            # Teams 会议号拼出的官方链接与邀请链接同口径：主按钮装客户端走客户端、
            # 否则走浏览器；装了客户端时另给“浏览器加入”强制走网页。
            modes.append({"key": "link", "label": "加入会议", "url": t["web"], "app": "",
                          "copy": "", "primary": not modes})
            modes.append({"key": "browser", "label": "浏览器加入", "url": t["web"], "app": "",
                          "copy": "", "primary": False})
        else:
            modes.append({"key": "web", "label": "浏览器加入", "url": t["web"], "app": "",
                          "copy": "", "primary": not modes})
    if t.get("code"):
        modes.append({"key": "copy", "label": "复制会议号", "url": "", "app": "",
                      "copy": t["code"], "primary": not modes})
    return {"platform": name, "code": t.get("code") or "", "pwd": t.get("pwd") or "",
            "key": t.get("key") or "", "hint": t.get("hint") or "",
            "page": t.get("page") or "", "modes": modes}


def _parse_rrule(value: str) -> Dict[str, str]:
    out = {}
    for part in value.split(";"):
        if "=" in part:
            k, v = part.split("=", 1)
            out[k.upper()] = v
    return out


def _expand_recurrence(start_dt: datetime, rule: Dict[str, str], limit: int = 120) -> List[datetime]:
    """展开常见的 RRULE（DAILY/WEEKLY/MONTHLY/YEARLY + INTERVAL/COUNT/UNTIL/BYDAY）。"""
    freq = rule.get("FREQ", "").upper()
    if freq not in ("DAILY", "WEEKLY", "MONTHLY", "YEARLY"):
        return [start_dt]
    try:
        interval = max(1, int(rule.get("INTERVAL", "1")))
    except ValueError:
        interval = 1
    count = None
    if rule.get("COUNT", "").strip().isdigit():
        count = int(rule["COUNT"].strip())
    until = None
    if rule.get("UNTIL"):
        u = rule["UNTIL"].strip()
        try:
            if u.endswith("Z"):
                until = (datetime.strptime(u[:-1], "%Y%m%dT%H%M%S")
                         .replace(tzinfo=timezone.utc).astimezone().replace(tzinfo=None))
            elif "T" in u:
                for f in ("%Y%m%dT%H%M%S", "%Y%m%dT%H%M"):
                    try:
                        until = datetime.strptime(u, f)
                        break
                    except ValueError:
                        continue
            else:
                # 纯日期 UNTIL 含当天整天，转为当天 23:59:59 参与比较
                until = datetime.strptime(u, "%Y%m%d").replace(hour=23, minute=59, second=59)
        except ValueError:
            until = None
    byday = [d for d in rule.get("BYDAY", "").split(",") if d]
    horizon = start_dt + timedelta(days=730)
    max_occ = min(limit, count) if count else limit

    out = [start_dt]
    if freq == "WEEKLY" and byday:
        # 有 BYDAY 时只认 BYDAY 指定的星期：DTSTART 不在集合内（导出器写错常见）
        # 就不再额外多出一场，避免导入后凭空插入一次会议
        valid_weekdays = {wd for wd in (_byday_weekday(c) for c in byday) if wd is not None}
        if not valid_weekdays:
            return [start_dt]
        out = []
        monday = start_dt - timedelta(days=start_dt.weekday())
        week = 0
        while len(out) < max_occ:
            # 兜底：即使 BYDAY 全部无法识别，也必须在视野尽头退出，不能死循环
            if monday + timedelta(days=7 * week * interval) > horizon:
                return out
            for code in sorted(byday, key=lambda x: (_byday_weekday(x)
                                                     if _byday_weekday(x) is not None else 0)):
                wd = _byday_weekday(code)
                if wd is None:
                    continue
                cand = monday + timedelta(days=7 * week * interval + wd)
                cand = cand.replace(hour=start_dt.hour, minute=start_dt.minute)
                if cand < start_dt or cand in out:
                    continue
                if until and cand > until:
                    return out
                if cand > horizon:
                    return out
                out.append(cand)
                if len(out) >= max_occ:
                    return out
            week += 1
        return out

    def _nth(i: int) -> datetime:
        if freq == "DAILY":
            return start_dt + timedelta(days=interval * i)
        if freq == "WEEKLY":
            return start_dt + timedelta(weeks=interval * i)
        if freq == "MONTHLY":
            # 从原始开始日推进，避免 1/31 → 2/28 → 3/28 的链式漂移
            return _add_months(start_dt, interval * i)
        return _add_years_clamped(start_dt, interval * i)

    i = 1
    while len(out) < max_occ:
        try:
            cand = _nth(i)
        except (ValueError, OverflowError):
            break  # INTERVAL 大到超出日期范围时安全收尾
        i += 1
        if (until and cand > until) or cand > horizon:
            break
        out.append(cand)
    return out


def parse_ics(text: str, ref: str = "") -> List[Dict[str, Any]]:
    """解析 iCalendar 文本，返回候选日程列表（时间为本机时间）。"""
    lines = _ics_unfold(text)
    events: List[Dict[str, Any]] = []
    cur: Optional[Dict[str, Any]] = None
    stack: List[str] = []
    for line in lines:
        line = line.strip()
        if not line:
            continue
        upper = line.upper()
        if upper.startswith("BEGIN:"):
            comp = upper[6:].strip()
            stack.append(comp)
            if comp == "VEVENT":
                cur = {"props": {}, "desc": ""}
            continue
        if upper.startswith("END:"):
            comp = upper[4:].strip()
            if comp == "VEVENT" and cur is not None:
                events.append(cur)
                cur = None
            if stack and stack[-1] == comp:
                stack.pop()
            continue
        # VALARM 等子组件的属性不能覆盖会议正文
        if cur is None or not stack or stack[-1] != "VEVENT":
            continue
        parsed = _ics_parse_prop(line)
        if not parsed:
            continue
        name, params, value = parsed
        if (name in ("DTSTART", "DTEND", "SUMMARY", "LOCATION", "ORGANIZER", "ATTENDEE",
                     "DESCRIPTION", "RRULE", "UID", "STATUS", "DURATION", "CATEGORIES",
                     "URL", "CONFERENCE", "EXDATE", "RDATE", "RECURRENCE-ID")
                or name.startswith("X-")):
            if name in ("ATTENDEE", "CONFERENCE", "URL", "EXDATE", "RDATE"):
                cur["props"].setdefault(name, []).append((value, params))
            else:
                cur["props"][name] = (value, params)

    out: List[Dict[str, Any]] = []
    # RECURRENCE-ID 标记的是被改期的单场，展开主日程时要把原场次剔除
    recids: Dict[str, set] = {}
    for raw0 in events:
        p0 = raw0["props"]
        rid = p0.get("RECURRENCE-ID")
        uid0 = p0.get("UID")
        if rid and uid0:
            dt0 = _ics_dt(rid[0], rid[1])
            if dt0:
                recids.setdefault(uid0[0], set()).add(dt0)

    def _build(p: Dict[str, Any]) -> List[Dict[str, Any]]:
        status = p.get("STATUS", ("", {}))[0].upper()
        if status == "CANCELLED":
            return []
        tz_unknown: List[str] = []
        start_raw = p.get("DTSTART")
        if not start_raw:
            return []
        start = _ics_dt(start_raw[0], start_raw[1], tz_unknown)
        if not start:
            return []
        raw_start = (start_raw[0] or "").strip()
        # 少数导出器写 8 位日期却漏了 VALUE=DATE，按全天处理
        all_day = (start_raw[1].get("VALUE", "").upper() == "DATE"
                   or bool(re.fullmatch(r"\d{8}", raw_start)))
        end = None
        if p.get("DTEND"):
            end = _ics_dt(*p["DTEND"], unknown_tz=tz_unknown)
        elif p.get("DURATION"):
            end = _apply_duration(start, p["DURATION"][0])
        if all_day and end is None:
            # RFC 5545：VALUE=DATE 且无 DTEND/DURATION 时默认持续 1 天，
            # 否则 end 为空会让全天条目当天 00:00 起就被判逾期
            end = start + timedelta(days=1)
        title = _ics_unescape(p.get("SUMMARY", ("", {}))[0]).strip() or "未命名会议"
        loc = _ics_unescape(p.get("LOCATION", ("", {}))[0]).strip()
        organizer = _ics_unescape(p.get("ORGANIZER", ("", {}))[0]).strip()
        organizer = re.sub(r"^(mailto:|MAILTO:)", "", organizer)
        attendees = [_ics_unescape(a[0]).replace("mailto:", "") for a in p.get("ATTENDEE", [])]
        desc = _ics_unescape(p.get("DESCRIPTION", ("", {}))[0]).strip()
        link = _ics_link(p, loc, desc)

        starts = [(start, end)]
        rrule = p.get("RRULE")
        recurring = False
        warns = ["全天事件，提醒按 00:00 计算"] if all_day else []
        if tz_unknown:
            names = "、".join(dict.fromkeys(tz_unknown))
            warns.append(f"时区“{names}”未识别，已按本机时间，请核对")
        if rrule:
            recurring = True
            uid = p.get("UID", ("", {}))[0]
            skip = recids.get(uid, set())
            exdates = set()
            for val, prm in p.get("EXDATE", []):
                for token in val.split(","):
                    d0 = _ics_dt(token.strip(), prm)
                    if d0:
                        exdates.add(d0)
            occ = [s for s in _expand_recurrence(start, _parse_rrule(rrule[0]))
                   if s not in skip and s not in exdates]
            for val, prm in p.get("RDATE", []):
                for token in val.split(","):
                    d0 = _ics_dt(token.strip(), prm)
                    if d0 and d0 not in occ:
                        occ.append(d0)
            starts = []
            for s in occ:
                e = (s + (end - start)) if end else None
                starts.append((s, e))
            starts.sort(key=lambda x: x[0])
            if len(starts) > 120:
                warns.append("重复日程仅展开前 120 场")
        series_uid = p.get("UID", ("", {}))[0].strip() if recurring else ""

        base = {
            "title": title,
            "kind": KIND_MEETING,
            "location": loc,
            "link": link,
            "organizer": organizer,
            "attendees": "; ".join(a for a in attendees if a),
            "series_id": f"ics:{series_uid}" if series_uid else "",
            "repeat": "rrule" if recurring else "",
            "source": "ics",
            "source_ref": ref,
            "all_day": all_day,
            "tz_unknown": list(dict.fromkeys(tz_unknown)),
        }
        if not starts:
            warns = warns + ["重复日程的所有场次都被排除，未导入"]
            return [dict(base, start=None, end=None, note=desc, warnings=list(warns))]

        items: List[Dict[str, Any]] = []
        for i, (s, e) in enumerate(starts[:120]):
            note = desc
            if recurring and rrule:
                note = (note + "\n" if note else "") + f"[重复日程] {rrule[0]}"
                if i == 0:
                    note += "（已展开）"
            items.append(dict(base, start=to_iso(s), end=to_iso(e), note=note,
                              warnings=list(warns)))
        return items

    for raw in events:
        p = raw["props"]
        if not p:
            continue
        try:
            out.extend(_build(p))
        except Exception as exc:  # 单条坏事件不能拖垮整个文件
            title = _ics_unescape(p.get("SUMMARY", ("", {}))[0]).strip() or "未解析的日程"
            out.append({
                "title": title, "kind": KIND_MEETING, "start": None, "end": None,
                "all_day": False, "location": "", "link": "", "organizer": "",
                "attendees": "", "note": "", "series_id": "", "repeat": "",
                "source": "ics", "source_ref": ref, "tz_unknown": [],
                "warnings": [f"该条解析失败：{type(exc).__name__}: {exc}"],
            })
    return out


def _apply_duration(start: datetime, dur: str) -> Optional[datetime]:
    m = re.fullmatch(r"P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?)?(?:(\d+)S)?", dur.strip().upper())
    if not m:
        return None
    d, h, mi, s = (int(x) if x else 0 for x in m.groups())
    return start + timedelta(days=d, hours=h, minutes=mi, seconds=s)


# ---------------------------------------------------------------------------
# .eml 邮件解析
# ---------------------------------------------------------------------------

def _decode_mime(value: Optional[str]) -> str:
    if not value:
        return ""
    try:
        return str(make_header(decode_header(value)))
    except Exception:
        return value


def _msg_text(msg) -> str:
    """取正文纯文本；无纯文本则把 HTML 去标签。"""
    plain, html = "", ""
    for part in msg.walk():
        ctype = part.get_content_type()
        disposition = str(part.get("Content-Disposition") or "")
        if "attachment" in disposition.lower():
            continue
        if ctype == "text/plain" and not plain:
            plain = _payload_text(part)
        elif ctype == "text/html" and not html:
            html = _payload_text(part)
    if plain.strip():
        return plain
    if html.strip():
        return html_to_text(html)
    return plain


def _payload_text(part) -> str:
    try:
        payload = part.get_payload(decode=True)
    except Exception:
        payload = None
    if payload is None:
        return str(part.get_payload() or "")
    charset = part.get_content_charset() or "utf-8"
    for enc in (charset, "utf-8", "gb18030", "latin-1"):
        try:
            return payload.decode(enc)
        except Exception:
            continue
    return payload.decode("utf-8", "replace")


_HTML_BLOCK = {"p", "div", "tr", "li", "table", "thead", "tbody", "ul", "ol",
               "section", "article", "header", "footer", "blockquote", "pre",
               "h1", "h2", "h3", "h4", "h5", "h6"}


class _HTMLTextExtractor(HTMLParser):
    """线性 HTML 取文：跳过 script/style，块级标签换行，其余标签留空格。"""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.parts: List[str] = []
        self._skip = 0

    def handle_starttag(self, tag, attrs):
        tag = (tag or "").lower()
        if tag in ("script", "style"):
            self._skip += 1
            return
        if self._skip:
            return
        if tag == "br" or tag in _HTML_BLOCK:
            self.parts.append("\n")
        else:
            self.parts.append(" ")

    def handle_startendtag(self, tag, attrs):
        tag = (tag or "").lower()
        if self._skip or tag in ("script", "style"):
            return
        self.parts.append("\n" if tag == "br" or tag in _HTML_BLOCK else " ")

    def handle_endtag(self, tag):
        tag = (tag or "").lower()
        if tag in ("script", "style"):
            self._skip = max(0, self._skip - 1)
            return
        if self._skip:
            return
        if tag in _HTML_BLOCK:
            self.parts.append("\n")
        else:
            self.parts.append(" ")

    def handle_data(self, data):
        if not self._skip and data:
            self.parts.append(data)


def html_to_text(html: str) -> str:
    """把 HTML 正文转纯文本；对未闭合的 script/style 也保持线性耗时。"""
    if not html:
        return ""
    parser = _HTMLTextExtractor()
    parser.feed(html[:MAX_HTML_CHARS])
    parser.close()
    text = "".join(parser.parts).replace("\r\n", "\n").replace("\r", "\n")
    text = re.sub(r"[ \t\u00a0]+", " ", text)
    text = re.sub(r" *\n *", "\n", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


def parse_eml(raw: bytes, ref: str = "") -> List[Dict[str, Any]]:
    """解析 .eml：优先取内嵌 .ics 附件，否则从正文识别会议要素。"""
    msg = email.message_from_bytes(raw)
    subject = _decode_mime(msg.get("Subject"))
    organizer = _decode_mime(msg.get("From"))
    ics_texts: List[str] = []
    for part in msg.walk():
        fname = _decode_mime(part.get_filename())
        ctype = part.get_content_type()
        if ctype in ("text/calendar", "application/ics") or fname.lower().endswith(".ics"):
            t = _payload_text(part)
            if "BEGIN:VCALENDAR" in t.upper():
                ics_texts.append(t)
    if ics_texts:
        out: List[Dict[str, Any]] = []
        for t in ics_texts:
            for ev in parse_ics(t, ref=ref):
                ev["source"] = "eml"
                out.append(ev)
        return out

    body = _msg_text(msg)
    cands = parse_text(body, ref=ref, subject=subject)
    for c in cands:
        if not c.get("organizer"):
            c["organizer"] = organizer
    return cands


# ---------------------------------------------------------------------------
# 文本识别（微信/飞书/短信里的会议通知）
# ---------------------------------------------------------------------------

TITLE_KEYS = ["会议名称", "会议主题", "主题", "标题", "事项", "名称", "Subject", "Title", "Topic"]
TIME_KEYS = ["会议时间", "时间", "日期", "活动时间", "When", "Time", "Date"]
LOC_KEYS = ["会议地点", "地点", "会议室", "场地", "地址", "Location", "Venue", "Room"]
ORG_KEYS = ["主持人", "召集人", "组织者", "主办", "召集", "主持", "Chair", "Organizer"]
ATT_KEYS = ["参会人员", "参会人", "参会", "出席", "参加人员", "与会人员", "Attendees", "Participants"]

CN_NUM = {"一": 1, "二": 2, "三": 3, "四": 4, "五": 5, "六": 6, "七": 7, "八": 8, "九": 9, "十": 10,
          "十一": 11, "十二": 12}


def _norm(text: str) -> str:
    """全角转半角，保留换行。"""
    return unicodedata.normalize("NFKC", text or "")


def normalize_tags(text: str) -> str:
    """标签按中英文逗号、分号拆分，去重后用中文逗号拼接。"""
    parts = re.split(r"[,;，；]", text or "")
    seen: List[str] = []
    for part in parts:
        tag = part.strip()
        if tag and tag not in seen:
            seen.append(tag)
    return "，".join(seen)


def new_series_id() -> str:
    return uuid.uuid4().hex


def _field(lines: List[str], keys: List[str]) -> str:
    for line in lines:
        for key in keys:
            m = re.match(rf"^\s*(?:{key})\s*[::]\s*(.+)$", line, flags=re.IGNORECASE)
            if m:
                return m.group(1).strip().strip("。;；，,")
    return ""


def _date_from_match(kind: str, gd: Dict[str, str], today: Optional[date] = None) -> Optional[date]:
    today = today or date.today()
    if kind == "rel":
        delta = {"今天": 0, "今日": 0, "明天": 1, "明日": 1, "后天": 2, "大后天": 3}.get(gd["rel"], 0)
        return today + timedelta(days=delta)
    if kind == "weekday":
        wd = _weekday_cn(gd["wd"])
        if wd is None:
            return None
        prefix = gd.get("pre", "")
        monday = today - timedelta(days=today.weekday())
        d = monday + timedelta(days=wd)
        if prefix == "下下":
            d += timedelta(days=14)
        elif prefix == "下":
            d += timedelta(days=7)
        elif prefix == "上上":
            d -= timedelta(days=14)
        elif prefix == "上":
            d -= timedelta(days=7)
        elif prefix in ("", "本", "这"):
            if d < today:
                d += timedelta(days=7)
        return d
    if kind == "weekrel":
        monday = today - timedelta(days=today.weekday())
        delta = {"下下": 14, "下": 7, "上上": -14, "上": -7, "本": 0, "这": 0}.get(gd["pre"], 0)
        d = monday + timedelta(days=delta)
        if gd["pre"] in ("本", "这") and d < today:
            d = today
        return d
    y = int(gd.get("y") or today.year)
    m = int(gd.get("m"))
    d = int(gd.get("d"))
    try:
        out = date(y, m, d)
    except ValueError:
        return None
    if not gd.get("y") and out < today - timedelta(days=45):
        try:
            out = date(y + 1, m, d)
        except ValueError:
            pass
    return out


DATE_PATTERNS = [
    ("ymd", re.compile(r"(?P<y>20\d{2})\s*[年./-]\s*(?P<m>\d{1,2})\s*[月./-]\s*(?P<d>\d{1,2})\s*[日号]?")),
    ("md", re.compile(r"(?<!\d)(?P<m>\d{1,2})\s*月\s*(?P<d>\d{1,2})\s*[日号]")),
    ("ymd_us", re.compile(r"(?P<m>\d{1,2})/(?P<d>\d{1,2})/(?P<y>20\d{2})")),
    ("rel", re.compile(r"(?P<rel>今天|今日|明天|明日|大后天|后天)")),
    ("weekday", re.compile(r"(?P<pre>下下|上上|下|本|这|上)?\s*(?:周|星期|礼拜)\s*(?P<wd>[一二三四五六日天1-7])")),
    # 只写"下周/下下周"没写星期几：按该周周一暂存，并在 parse_quick 里给警告
    ("weekrel", re.compile(r"(?P<pre>下下|上上|下|本|这|上)\s*(?:周|星期|礼拜)(?![一二三四五六日天1-7])")),
]

EN_MONTH = {m.lower(): i for i, m in enumerate(
    ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"], 1)}
EN_MONTH_WORD_RE = re.compile(r"(?<![a-z])" + "|".join(EN_MONTH.keys()) + r"(?![a-z])", re.I)


def _safe_date(y: int, m: int, d: int) -> Optional[date]:
    try:
        return date(y, m, d)
    except ValueError:
        return None


def _find_dates(text: str, today: Optional[date] = None) -> List[Dict[str, Any]]:
    """返回 [{date, start, end}]，按出现顺序。"""
    found = []
    for name, pat in DATE_PATTERNS:
        for m in pat.finditer(text):
            gd = {k: v for k, v in m.groupdict().items() if v is not None}
            d = _date_from_match(name, gd, today)
            if d:
                found.append({"date": d, "start": m.start(), "end": m.end(), "kind": name})
    for m in re.finditer(r"(?P<d>\d{1,2})\s+(?P<mon>" + "|".join(EN_MONTH.keys()) + r")[a-z]*\.?\s+(?P<y>20\d{2})", text, re.I):
        d0 = _safe_date(int(m.group("y")), EN_MONTH[m.group("mon").lower()], int(m.group("d")))
        if d0:
            found.append({"date": d0, "start": m.start(), "end": m.end(), "kind": "en"})
    for m in re.finditer(r"(?P<mon>" + "|".join(EN_MONTH.keys()) + r")[a-z]*\.?\s+(?P<d>\d{1,2}),?\s+(?P<y>20\d{2})", text, re.I):
        d0 = _safe_date(int(m.group("y")), EN_MONTH[m.group("mon").lower()], int(m.group("d")))
        if d0:
            found.append({"date": d0, "start": m.start(), "end": m.end(), "kind": "en"})
    prio = {"ymd": 0, "en": 1, "ymd_us": 1, "md": 2, "weekday": 3, "rel": 3, "weekrel": 4}
    found.sort(key=lambda x: (x["start"], prio[x["kind"]]))
    # 去重：区间重叠时只保留更具体的一条（ymd 优先于 md）。
    # 不能只看 start 距离：“2026年11月20日”会同时命中 ymd 和 md，两段是嵌套的。
    dedup: List[Dict[str, Any]] = []
    for f in found:
        if dedup:
            last = dedup[-1]
            overlap = f["start"] < last["end"] and last["start"] < f["end"]
            if overlap:
                if prio[f["kind"]] >= prio[last["kind"]]:
                    continue
                dedup.pop()
        dedup.append(f)
    return dedup


TIME_RE = re.compile(
    r"(?P<period>凌晨|清晨|早上|早晨|上午|中午|午后|下午|傍晚|晚上|晚间)?\s*"
    r"(?P<h>\d{1,2})\s*(?::\s*(?P<mi>\d{1,2})|点\s*(?P<mi2>\d{1,2})?\s*分?|时\s*(?P<mi3>\d{1,2})?)"
    r"(?P<half>\s*半)?"
)
SEP_RE = re.compile(r"\s*[-~—–至到]\s*")


def _adjust_hour(h: int, period: str) -> int:
    period = period or ""
    if period in ("下午", "午后", "傍晚", "晚上", "晚间"):
        return h + 12 if h < 12 else h
    if period == "中午":
        return h if h >= 11 else h + 12
    if period in ("凌晨", "清晨"):
        return 0 if h == 12 else h
    return h


def _find_times(text: str) -> List[Dict[str, Any]]:
    out = []
    for m in TIME_RE.finditer(text):
        token = m.group(0)
        # “第3点要求”是条目编号，不是 03:00
        if "点" in token and re.search(r"第\s*$", text[:m.start()]):
            continue
        h = int(m.group("h"))
        mi_raw = m.group("mi") or m.group("mi2") or m.group("mi3") or "0"
        try:
            mi = int(mi_raw)
        except ValueError:
            mi = 0
        if m.group("half") and mi == 0:
            mi = 30
        if h > 23 or mi > 59:
            continue
        out.append({"h": h, "mi": mi, "period": m.group("period") or "",
                    "start": m.start(), "end": m.end()})
    return out


def _time_to_dt(d: date, t: Dict[str, Any]) -> datetime:
    h = _adjust_hour(t["h"], t["period"])
    return datetime.combine(d, time(h % 24, t["mi"]))


def _valid_time(t: Dict[str, Any]) -> bool:
    return 0 <= t["h"] <= 23 and 0 <= t["mi"] <= 59


def _clean_title(t: str) -> str:
    t = re.sub(r"^(会议通知|通知|会议提醒)\s*[::]?\s*", "", t).strip()
    t = re.sub(r"[【\[].*?[】\]]\s*", lambda m: m.group(0) if len(m.group(0)) > 2 else "", t)
    return t.strip(" 　:：。.")


TITLE_INLINE = re.compile(r"(?:召开|举行|举办|组织)(?:了)?\s*([^。，,;；\n]{2,60})")
LOC_INLINE = re.compile(r"在\s*([^。，,;；\n]{2,30}?)\s*(?:召开|举行|举办|开会)")


def _guess_title(lines: List[str], subject: str, raw: str = "") -> str:
    for key in TITLE_KEYS:
        v = _field(lines, [key])
        if v:
            return _clean_title(v)
    if raw:
        m = TITLE_INLINE.search(raw)
        if m:
            cand = _clean_title(m.group(1))
            if len(cand) >= 3 and cand not in ("会议", "会"):
                return cand
    if subject:
        return _clean_title(subject)
    for line in lines:
        if 2 <= len(line) <= 60 and re.search(r"会议|培训|评审|例会|座谈|汇报|交流|研讨|宣贯|启动会|协调会", line):
            return _clean_title(line)
    for line in lines:
        if 2 <= len(line) <= 60:
            return _clean_title(line)
    return "未命名会议"


def parse_text(text: str, ref: str = "", subject: str = "", organizer: str = "") -> List[Dict[str, Any]]:
    """从自由文本里识别会议：日期 + 时间段 + 地点 + 召集人 + 参会人。"""
    if len(text or "") > MAX_IMPORT_CHARS:
        raise ValueError("文本过长，超过 4,000,000 字符上限，请分段识别。")
    raw = _norm(text)
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip()]
    if not lines:
        return []
    title = _guess_title(lines, subject, raw)
    location = _field(lines, LOC_KEYS)
    if not location:
        m = LOC_INLINE.search(raw)
        if m:
            location = m.group(1).strip(" 　:：")
    org = _field(lines, ORG_KEYS) or organizer
    attendees = _field(lines, ATT_KEYS)
    link = _best_url(raw)
    time_field = _field(lines, TIME_KEYS)

    dates = _find_dates(raw)
    if not dates:
        return [{
            "title": title, "kind": KIND_MEETING, "start": None, "end": None,
            "location": location, "link": link, "organizer": org, "attendees": attendees,
            "note": raw.strip()[:500], "source": "text", "source_ref": ref,
            "warnings": ["未识别到日期，请手动补充时间"],
        }]

    # 优先：同时带日期与时间的行；否则退化为全文第一组日期+时间
    picks: List[Dict[str, Any]] = []
    for ln in lines:
        d_matches = _find_dates(ln)
        if not d_matches:
            continue
        tm = _find_times(ln)
        if not tm:
            continue
        picks.append({"line": ln, "date": d_matches[0]["date"], "times": tm})
    if not picks:
        tm_all = _find_times(time_field or raw)
        if not tm_all:
            tm_all = _find_times(raw)
        base_date = dates[0]["date"]
        picks = [{"line": time_field or raw, "date": base_date, "times": tm_all}] if tm_all else []

    out: List[Dict[str, Any]] = []
    for pick in picks[:20]:
        d = pick["date"]
        tm = pick["times"]
        start = _time_to_dt(d, tm[0])
        end = None
        # 形如 14:00-15:30 / 14:00 至 16:00
        nxt = tm[1] if len(tm) > 1 else None
        if nxt:
            seg = text_between(pick["line"], tm[0]["end"], nxt["start"])
            if SEP_RE.match(seg or ""):
                end = _time_to_dt(d, nxt)
        if end and end <= start:
            end = None
        out.append({
            "title": title, "kind": KIND_MEETING, "start": to_iso(start), "end": to_iso(end),
            "location": location, "link": link, "organizer": org, "attendees": attendees,
            "note": raw.strip()[:800], "source": "text", "source_ref": ref,
            "warnings": [],
        })
    if not out:
        d = dates[0]["date"]
        out.append({
            "title": title, "kind": KIND_MEETING,
            "start": to_iso(datetime.combine(d, time(9, 0))),
            "end": None, "location": location, "link": link, "organizer": org, "attendees": attendees,
            "note": raw.strip()[:800], "source": "text", "source_ref": ref,
            "warnings": ["只识别到日期，时间默认 09:00，请核对"],
        })
    return out


def text_between(s: str, a: int, b: int) -> str:
    if a > b:
        return ""
    return s[a:b]


REPEAT_WITH_DAY_RE = re.compile(r"每(?:个)?月\s*(\d{1,2})\s*[日号]")
INLINE_AT_RE = re.compile(r"(?:^|\s)在\s*([^，,。；;、\s]{2,28})(?=\s|$)")


def _extract_repeat(text: str):
    """返回 (repeat, 去掉重复词后的文本, 每月日号或 None)。"""
    repeat = REPEAT_NONE
    monthly_day = None
    if re.search(r"每两(?:个)?(?:周|星期|礼拜)", text):
        repeat = REPEAT_BIWEEKLY
        text = re.sub(r"每两(?:个)?(?:周|星期|礼拜)", " ", text)
    elif re.search(r"每(?:一)?(?:天|日)|天天", text):
        repeat = REPEAT_DAILY
        # “每天/每日/每一天/天天”都当每日；去掉后由后续逻辑补首场日期
        text = re.sub(r"每(?:一)?(?:天|日)|天天", " ", text)
    elif re.search(r"每(?:个)?(?=周|星期|礼拜)", text):
        repeat = REPEAT_WEEKLY
        # 只去掉“每/每个”，保留“周五”“星期五”，日期解析才能用
        text = re.sub(r"每(?:个)?(?=周|星期|礼拜)", "", text)
    else:
        m = REPEAT_WITH_DAY_RE.search(text)
        if m:
            repeat = REPEAT_MONTHLY
            monthly_day = int(m.group(1))
            text = text[:m.start()] + " " + text[m.end():]
        elif re.search(r"每(?:个)?月", text):
            repeat = REPEAT_MONTHLY
            text = re.sub(r"每(?:个)?月", " ", text)
    text = re.sub(r"周\s*周", "周", text)
    return repeat, text, monthly_day


def _monthly_anchor(day: int, today: date) -> date:
    """每月 N 号：取今天之后最近的一个 N 号，月末按当月最后一天夹取。"""
    y, m = today.year, today.month
    last = calendar.monthrange(y, m)[1]
    first = date(y, m, min(max(day, 1), last))
    if first > today:
        return first
    y, m = (y + 1, 1) if m == 12 else (y, m + 1)
    last = calendar.monthrange(y, m)[1]
    return date(y, m, min(max(day, 1), last))


def parse_quick(text: str, kind: str = KIND_MEETING,
                now: Optional[datetime] = None) -> Dict[str, Any]:
    """一句话新建：识别标题、日期、时间、地点和“每日/每周/每两周/每月”。

    返回的 dict 可直接作为 EventDialog 的草稿；识别不到日期时 start 为 None，
    由界面提示补充，不猜测日期。
    """
    now = now or datetime.now()
    raw = _norm(text).strip()
    draft: Dict[str, Any] = {
        "title": "", "kind": kind, "start": None, "end": None,
        "location": "", "link": "", "organizer": "", "attendees": "",
        "repeat": REPEAT_NONE, "note": "", "source": "quick",
        "warnings": [],
    }
    if not raw:
        draft["warnings"].append("内容为空")
        return draft

    repeat, work, monthly_day = _extract_repeat(raw)
    draft["repeat"] = repeat

    dates = _find_dates(work, now.date())
    has_date = bool(dates)
    if not dates and monthly_day and repeat == REPEAT_MONTHLY:
        dates = [{"date": _monthly_anchor(monthly_day, now.date()), "start": 0, "end": 0, "kind": "monthly"}]
        has_date = True
    if not dates and repeat == REPEAT_DAILY:
        # “每天 9 点”本身没有日期词：先按今天，时点已过再顺延到明天
        dates = [{"date": now.date(), "start": 0, "end": 0, "kind": "daily"}]
    times = _find_times(work)

    # 标题：去掉日期、时间、地点后的剩余文字。
    # 先把重叠/相接的区间合并，再倒序删除，避免“2026年11月20日”同时命中
    # ymd 与 md 时按原下标删两遍、把标题吃残。
    spans = sorted({(d["start"], d["end"]) for d in dates} |
                   {(t["start"], t["end"]) for t in times})
    merged = []
    for s, e in spans:
        if merged and s <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    title_text = work
    for s, e in reversed(merged):
        title_text = title_text[:s] + " " + title_text[e:]

    location = _field([work], LOC_KEYS)
    loc_span = None
    if not location:
        m = LOC_INLINE.search(title_text)
        if m:
            location = m.group(1).strip(" 　:：")
            loc_span = (m.start(), m.end())
        else:
            m = INLINE_AT_RE.search(title_text)
            if m:
                location = m.group(1).strip(" 　:：")
                loc_span = (m.start(), m.end())
    if location:
        title_text = re.sub(r"(?:地点|地址)\s*[：:]\s*" + re.escape(location), " ", title_text)
    if loc_span:
        title_text = title_text[:loc_span[0]] + " " + title_text[loc_span[1]:]

    title = re.sub(r"[，,。；;、]+", " ", title_text)
    title = re.sub(r"\s+", " ", title).strip(" 　-—:：")
    title = re.sub(r"^(?:在|于)\s*", "", title)
    title = re.sub(r"^[\s\-~—–至到]+", "", title)
    if kind == KIND_TASK:
        title = re.sub(r"\s*(?:前完成|之前完成|截止)\s*$", "", title)
    title = title.strip(" 　:：。.")
    if title in ("", "开会", "会议", "安排", "提醒"):
        title = "新任务" if kind == KIND_TASK else "新会议"
    if len(title) > 60:
        title = title[:60]
    draft["title"] = title
    draft["location"] = location
    draft["link"] = _best_url(raw) or ""
    draft["organizer"] = _field([work], ORG_KEYS) or ""
    draft["attendees"] = _field([work], ATT_KEYS) or ""

    if not dates:
        draft["warnings"].append("未识别到日期，请补充“明天/周五/11月20日”等")
        return draft

    if dates[0]["kind"] == "weekrel":
        word = work[dates[0]["start"]:dates[0]["end"]]
        draft["warnings"].append(f"只写了“{word}”没写星期几，暂按该周周一，请核对")

    d = dates[0]["date"]
    if not times:
        start = datetime.combine(d, time(9, 0))
        if repeat == REPEAT_DAILY and not has_date and start < now:
            start += timedelta(days=1)
        draft["start"] = to_iso(start)
        draft["warnings"].append("未识别到具体时间，暂按 09:00，请核对")
        return draft

    start = _time_to_dt(d, times[0])
    end = None
    if len(times) > 1:
        second = dict(times[1])
        if not second.get("period") and times[0].get("period"):
            # “下午3点到4点”的后半段沿用前半段的时段词
            second["period"] = times[0]["period"]
        seg = text_between(work, times[0]["end"], times[1]["start"])
        if SEP_RE.match(seg or ""):
            end = _time_to_dt(d, second)
            if end <= start:
                end = None
    if repeat == REPEAT_DAILY and not has_date and start < now:
        start += timedelta(days=1)
        if end:
            end += timedelta(days=1)
        draft["warnings"].append("今日时点已过，首场顺延到明天")
    draft["start"] = to_iso(start)
    draft["end"] = to_iso(end) if end else None
    return draft


# ---------------------------------------------------------------------------
# 节假日安排表与工作日判断
# ---------------------------------------------------------------------------

_DATE_TOKEN_RE = re.compile(
    r"(?P<y>20\d{2})\s*(?:年|[-/.])\s*(?P<m>\d{1,2})\s*(?:月|[-/.])\s*(?P<d>\d{1,2})\s*[日号]?"
    r"|(?P<y8>20\d{2})(?P<m8>\d{2})(?P<d8>\d{2})"
    r"|(?P<m2>\d{1,2})\s*月\s*(?P<d2>\d{1,2})\s*[日号]?"
)
_HOLIDAY_RANGE_RE = re.compile(
    r"^\s*(?:[（(][^（）()]{0,8}[）)])?\s*[至到—–\-~～]\s*(?:[（(][^（）()]{0,8}[）)])?\s*$")
_HOLIDAY_RANGE_TAIL_RE = re.compile(
    r"^\s*(?:[（(][^（）()]{0,8}[）)])?\s*[至到—–\-~～、及和]\s*(?:[（(][^（）()]{0,8}[）)])?\s*"
    r"(?P<d>\d{1,2})\s*[日号]")
_HOLIDAY_WORK_WORDS = ("上班", "补班", "工作日")
_HOLIDAY_OFF_WORDS = ("放假", "休假", "休息", "节假日", "节日", "调休", "休")
_HOLIDAY_HEADER_WORDS = ("日期", "时间", "星期", "放假", "上班", "补班", "调休",
                         "节日", "名称", "备注", "类型", "安排")


def is_workday(d: date, calendar_map: Optional[Dict[str, str]] = None) -> bool:
    """是否工作日：表里标“上班”的补班日算工作日，标“放假”的算休息日，其余按周一至周五。"""
    kind = (calendar_map or {}).get(d.isoformat(), "")
    if kind == HOLIDAY_WORK:
        return True
    if kind == HOLIDAY_OFF:
        return False
    return d.weekday() < 5


def _looks_work(text: str) -> bool:
    return any(w in (text or "") for w in _HOLIDAY_WORK_WORDS)


def _looks_off(text: str) -> bool:
    return any(w in (text or "") for w in _HOLIDAY_OFF_WORDS)


def _find_date_tokens(text: str) -> List[Dict[str, Any]]:
    """找出文本里的日期片段（年份可省略），并补出“10月1日至7日”省略月份的结束日。"""
    text = text or ""
    out: List[Dict[str, Any]] = []
    for m in _DATE_TOKEN_RE.finditer(text):
        g = m.groupdict()
        try:
            if g.get("y"):
                y, mo, d = int(g["y"]), int(g["m"]), int(g["d"])
            elif g.get("y8"):
                y, mo, d = int(g["y8"]), int(g["m8"]), int(g["d8"])
            else:
                y, mo, d = None, int(g["m2"]), int(g["d2"])
        except (TypeError, ValueError):
            continue
        if not (1 <= mo <= 12 and 1 <= d <= 31):
            continue
        out.append({"start": m.start(), "end": m.end(), "y": y, "m": mo, "d": d})
    extra: List[Dict[str, Any]] = []
    for i, tok in enumerate(out):
        nxt = out[i + 1]["start"] if i + 1 < len(out) else len(text)
        cursor = tok["end"]
        while cursor < nxt:
            m = _HOLIDAY_RANGE_TAIL_RE.match(text[cursor:nxt])
            if not m:
                break
            d = int(m.group("d"))
            if not 1 <= d <= 31:
                break
            extra.append({"start": cursor + m.start("d"), "end": cursor + m.end("d"),
                          "y": None, "m": tok["m"], "d": d})
            cursor += m.end()
    if extra:
        out = sorted(out + extra, key=lambda t: t["start"])
    return out


def _resolve_holiday_date(tok: Dict[str, Any], default_year: int,
                          prev: Optional[date] = None) -> Optional[date]:
    y = tok.get("y") or (prev.year if prev else default_year)
    try:
        return date(int(y), int(tok["m"]), int(tok["d"]))
    except (TypeError, ValueError):
        return None


def _expand_holiday_tokens(text: str, default_year: int) -> List[date]:
    """把一段文字里的日期（含范围）展开成逐日列表。"""
    tokens = _find_date_tokens(text)
    if not tokens:
        return []
    out: List[date] = []
    used = set()
    for i, tok in enumerate(tokens):
        if i in used:
            continue
        if i + 1 < len(tokens):
            gap = text[tok["end"]:tokens[i + 1]["start"]]
            if _HOLIDAY_RANGE_RE.match(gap):
                a = _resolve_holiday_date(tok, default_year)
                if a:
                    b = _resolve_holiday_date(tokens[i + 1], default_year, a)
                    if b is not None and b < a:
                        try:  # 跨年范围，如 12月30日至1月2日
                            b = date(b.year + 1, b.month, b.day)
                        except ValueError:
                            b = None
                    if b is not None and a <= b and (b - a).days <= 60:
                        cur = a
                        while cur <= b:
                            out.append(cur)
                            cur += timedelta(days=1)
                        used.add(i + 1)
                        continue
        d = _resolve_holiday_date(tok, default_year)
        if d:
            out.append(d)
    return out


def _parse_holiday_text(text: str, default_year: int,
                        default_kind: str = HOLIDAY_OFF) -> List[Dict[str, str]]:
    """把一段文字（一个单元格/一行）拆成节假日条目。"""
    entries: List[Dict[str, str]] = []
    src = str(text or "").strip()
    if not src:
        return entries
    for sent in re.split(r"[。；;\r\n]+", src):
        if not sent.strip():
            continue
        pieces = [sent]
        # 同一句里既有放假又有上班时，按逗号拆开各自判断
        if _looks_work(sent) and _looks_off(sent):
            pieces = [p for p in re.split(r"[，,]+", sent) if p.strip()]
        for piece in pieces:
            dates = _expand_holiday_tokens(piece, default_year)
            if not dates:
                continue
            if _looks_work(piece):
                kind = HOLIDAY_WORK
            elif _looks_off(piece):
                kind = HOLIDAY_OFF
            else:
                kind = default_kind
            name = re.sub(r"\s+", " ", piece).strip(" ：:，,。；;、-—")[:40]
            for d in dates:
                entries.append({"day": d.isoformat(), "kind": kind, "name": name})
    return entries


def _col_letters_to_index(letters: str) -> int:
    n = 0
    for ch in letters:
        n = n * 26 + (ord(ch.upper()) - 64)
    return n - 1


def _excel_cell_text(raw: str) -> str:
    """Excel 数字单元格：日期序列号转 YYYY-MM-DD，整数去掉小数点。"""
    s = (raw or "").strip()
    if not s:
        return ""
    try:
        f = float(s)
    except ValueError:
        return s
    if f == int(f) and 20000 <= f <= 80000:  # 1954-2119 之间的日期序列号
        try:
            return (date(1899, 12, 30) + timedelta(days=int(f))).isoformat()
        except OverflowError:
            return s
    if f == int(f):
        return str(int(f))
    return s


def _zip_read_limited(zf, name: str, limit: Optional[int] = None) -> bytes:
    """读取 zip 内单个文件并限制解压后大小，防止小压缩包解压出超大内容耗尽内存。"""
    if limit is None:
        limit = MAX_ZIP_MEMBER_BYTES
    try:
        info = zf.getinfo(name)
    except KeyError:
        raise ValueError(f"文件缺少必要内容：{name}")
    if info.file_size > limit:
        raise ValueError("表格内部内容过大（解压后超过上限），请删减内容或另存为 CSV 后再导入。")
    with zf.open(info) as fh:
        data = fh.read(limit + 1)
    if len(data) > limit:
        raise ValueError("表格内部内容过大（解压后超过上限），请删减内容或另存为 CSV 后再导入。")
    return data


def _xlsx_sheets(path: str) -> List[List[List[str]]]:
    """只用标准库读 .xlsx（zip + XML），返回按工作表分组的二维文本。"""
    import zipfile
    import xml.etree.ElementTree as ET

    ns = "{http://schemas.openxmlformats.org/spreadsheetml/2006/main}"
    sheets: List[List[List[str]]] = []
    with zipfile.ZipFile(path) as zf:
        names = set(zf.namelist())
        shared: List[str] = []
        if "xl/sharedStrings.xml" in names:
            root = ET.fromstring(_zip_read_limited(zf, "xl/sharedStrings.xml"))
            for si in root.findall(ns + "si"):
                shared.append("".join(t.text or "" for t in si.iter(ns + "t")))
        sheet_files = sorted(
            (n for n in names if re.match(r"xl/worksheets/sheet\d+\.xml$", n)),
            key=lambda n: int(re.search(r"sheet(\d+)\.xml$", n).group(1)))
        for sf in sheet_files:
            try:
                root = ET.fromstring(_zip_read_limited(zf, sf))
            except ET.ParseError:
                continue
            rows: List[List[str]] = []
            for row_el in root.iter(ns + "row"):
                cells: Dict[int, str] = {}
                max_col = -1
                auto_idx = 0
                for c in row_el.findall(ns + "c"):
                    ref = c.get("r") or ""
                    m = re.match(r"([A-Za-z]+)", ref)
                    col = _col_letters_to_index(m.group(1)) if m else auto_idx
                    auto_idx = col + 1
                    t = c.get("t") or ""
                    v_el = c.find(ns + "v")
                    raw = (v_el.text or "") if v_el is not None and v_el.text else ""
                    if t == "s":
                        try:
                            val = shared[int(raw)]
                        except (ValueError, IndexError):
                            val = ""
                    elif t == "inlineStr":
                        val = "".join(x.text or "" for x in c.iter(ns + "t"))
                    elif t in ("str", "e", "b"):
                        val = raw
                    else:
                        val = _excel_cell_text(raw)
                    cells[col] = str(val).strip()
                    if col > max_col:
                        max_col = col
                if max_col >= 0:
                    rows.append([cells.get(i, "") for i in range(max_col + 1)])
            sheets.append(rows)
    return sheets


def _docx_sheets(path: str) -> List[List[List[str]]]:
    """读 .docx 的表格（按行）与正文段落，标准库 zip + XML 即可。"""
    import zipfile
    import xml.etree.ElementTree as ET

    ns = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"

    def text_of(el) -> str:
        return "".join(t.text or "" for t in el.iter(ns + "t")).strip()

    rows: List[List[str]] = []
    with zipfile.ZipFile(path) as zf:
        root = ET.fromstring(_zip_read_limited(zf, "word/document.xml"))
    body = root.find(ns + "body")
    if body is None:
        return [rows]
    for el in list(body):
        if el.tag == ns + "tbl":
            for tr in el.findall(ns + "tr"):
                cells = [text_of(tc) for tc in tr.findall(ns + "tc")]
                if any(cells):
                    rows.append(cells)
        elif el.tag == ns + "p":
            txt = text_of(el)
            if txt:
                rows.append([txt])
    return [rows]


def _text_sheets(path: str, suffix: str) -> List[List[List[str]]]:
    with open(path, "rb") as f:
        text = _decode_bytes(f.read())
    rows: List[List[str]] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if suffix == ".tsv" or "\t" in line:
            cells = line.split("\t")
        elif "," in line:
            try:
                cells = next(csv.reader([line]))
            except Exception:
                cells = line.split(",")
        elif "，" in line:
            cells = line.split("，")
        else:
            cells = [line]
        rows.append([str(c).strip() for c in cells])
    return [rows]


def _ics_sheets(path: str) -> List[List[str]]:
    with open(path, "rb") as f:
        text = _decode_bytes(f.read())
    rows: List[List[str]] = []
    try:
        for ev in parse_ics(text, ref=os.path.basename(path)):
            m = re.match(r"(\d{4}-\d{2}-\d{2})", str(ev.get("start") or ""))
            if m:
                rows.append([m.group(1), str(ev.get("title") or "").strip()])
    except Exception:
        rows = []
    return [rows]


def _header_col_kind(cell: str) -> str:
    if _looks_work(cell):
        return HOLIDAY_WORK
    if _looks_off(cell):
        return HOLIDAY_OFF
    return ""


def _row_holiday_name(cells: List[str], date_idx: List[int], header: List[str]) -> str:
    """从表格同行取节日名称：优先表头含“名称/节日”的列，其次第一个像文字的单元格。"""
    if header:
        for i, h in enumerate(header):
            if i in date_idx or i >= len(cells) or not cells[i]:
                continue
            if ("名称" in h or "节日" in h) and "时间" not in h and "日期" not in h:
                return cells[i][:40]
    for i, c in enumerate(cells):
        if i in date_idx or not c:
            continue
        if re.fullmatch(r"(?:周|星期)[一二三四五六日天]", c.strip()):
            continue
        if re.fullmatch(r"[\d\s./%-]+", c.strip()):
            continue
        return c[:40]
    return ""


def _holidays_from_sheets(sheets: List[List[List[str]]],
                          filename: str = "") -> List[Dict[str, str]]:
    flat = [str(c or "") for rows in sheets for row in rows for c in row]
    years = re.findall(r"(?<!\d)(20\d{2})(?!\d)", " ".join(flat))
    if not years:
        years = re.findall(r"(?<!\d)(20\d{2})(?!\d)", filename)
    default_year = int(max(set(years), key=years.count)) if years else date.today().year

    found: Dict[str, Dict[str, str]] = {}
    for rows in sheets:
        header: List[str] = []
        for row in rows:
            cells = [str(c or "").strip() for c in row]
            if not any(cells):
                continue
            date_idx = [i for i, c in enumerate(cells) if _find_date_tokens(c)]
            if not date_idx:
                if any(any(w in c for w in _HOLIDAY_HEADER_WORDS) for c in cells):
                    header = cells
                continue
            row_work = any(_looks_work(c) for c in cells)
            row_off = any(_looks_off(c) for c in cells)
            row_kind = ""
            if len(date_idx) == 1:  # 多个日期格时只信各自格内的关键词/列标题，避免互相带偏
                row_kind = HOLIDAY_WORK if row_work else (HOLIDAY_OFF if row_off else "")
            row_name = _row_holiday_name(cells, date_idx, header)
            for idx in date_idx:
                cell = cells[idx]
                col_kind = _header_col_kind(header[idx]) if idx < len(header) else ""
                if _looks_work(cell):
                    default_kind = HOLIDAY_WORK
                elif _looks_off(cell):
                    default_kind = HOLIDAY_OFF
                else:
                    default_kind = col_kind or row_kind or HOLIDAY_OFF
                for e in _parse_holiday_text(cell, default_year, default_kind):
                    if row_name and e.get("name") in ("", cell.strip()[:40]):
                        e["name"] = row_name
                    found[e["day"]] = e
    return [found[d] for d in sorted(found)]


def parse_holiday_file(path: str) -> List[Dict[str, str]]:
    """解析节假日安排表，返回 [{'day': 'YYYY-MM-DD', 'kind': 'off'|'work', 'name': str}]。

    支持 .xlsx / .csv / .txt / .tsv / .ics / .docx。表里“放假/休假/休息/调休”记为休息日，
    “上班/补班/工作日”记为调休上班日（同格出现时“上班”优先）。
    """
    if not path or not os.path.isfile(path):
        raise ValueError("文件不存在。")
    try:
        size = os.path.getsize(path)
    except OSError:
        size = 0
    if size > MAX_IMPORT_BYTES:
        raise ValueError("文件超过 20 MB 上限，请另存为更小的表再导入。")
    suffix = os.path.splitext(path)[1].lower()
    name = os.path.basename(path)
    if suffix == ".xlsx":
        sheets = _xlsx_sheets(path)
    elif suffix == ".docx":
        sheets = _docx_sheets(path)
    elif suffix == ".ics":
        sheets = _ics_sheets(path)
    elif suffix in (".csv", ".txt", ".tsv"):
        sheets = _text_sheets(path, suffix)
    elif suffix == ".xls":
        raise ValueError("暂不支持旧版 .xls，请在 Excel/WPS 里另存为 .xlsx 或 .csv 后再导入。")
    else:
        raise ValueError("只支持 .xlsx / .csv / .txt / .ics / .docx 格式的节假日表。")
    entries = _holidays_from_sheets(sheets, name)
    if not entries:
        raise ValueError(
            "没有从表里识别到日期。请确认表中有 2026-10-01、2026年10月1日 或 10月1日 这样的日期，"
            "放假/上班写在日期同一行即可。")
    return entries


def add_months(dt: datetime, months: int) -> datetime:
    """加月份；目标月没有该日号时取当月最后一天（1 月 31 日 → 2 月 28/29 日）。"""
    month0 = dt.month - 1 + months
    year = dt.year + month0 // 12
    month = month0 % 12 + 1
    day = min(dt.day, calendar.monthrange(year, month)[1])
    return dt.replace(year=year, month=month, day=day)


def _series_step(start: datetime, repeat: str, i: int) -> datetime:
    if repeat == REPEAT_MONTHLY:
        return add_months(start, i)
    if repeat == REPEAT_BIWEEKLY:
        return start + timedelta(weeks=2 * i)
    if repeat == REPEAT_DAILY:
        return start + timedelta(days=i)
    return start + timedelta(weeks=i)


def series_times(start: datetime, end: Optional[datetime],
                 repeat: str, count: Optional[int] = None,
                 skip_nonwork: bool = False,
                 holidays: Optional[Dict[str, str]] = None) -> List[tuple]:
    """按重复规则生成 (start, end) 序列；end 按开始时的时长平移。

    skip_nonwork=True 时跳过周末与节假日（表里标“上班”的补班日按工作日算），
    实际生成的场次数仍为 count，不够就继续往后找；永远落不到工作日时返回空列表。
    """
    if not repeat:
        return [(start, end)]
    n = count or REPEAT_COUNTS.get(repeat, 1)
    duration = (end - start) if end else None
    out: List[tuple] = []
    if not skip_nonwork:
        for i in range(n):
            s = _series_step(start, repeat, i)
            e = (s + duration) if duration is not None else None
            out.append((s, e))
        return out
    cal = holidays or {}
    # 扫描上限：防止“每周六 + 跳过周末”这类永远落不到工作日的规则死循环
    max_steps = max(n * 40, 400)
    for i in range(max_steps):
        s = _series_step(start, repeat, i)
        if not is_workday(s.date(), cal):
            continue
        e = (s + duration) if duration is not None else None
        out.append((s, e))
        if len(out) >= n:
            break
    return out


# ---------------------------------------------------------------------------
# 统一入口与导出
# ---------------------------------------------------------------------------

def parse_file(path: str) -> List[Dict[str, Any]]:
    """按内容而非扩展名判断格式：VCALENDAR → ics；RFC822 邮件 → eml；其余按文本。"""
    try:
        size = os.path.getsize(path)
    except OSError:
        size = 0
    if size > MAX_IMPORT_BYTES:
        raise ValueError("文件超过 20 MB 上限，请先拆分或另存为更小的文件。")
    with open(path, "rb") as f:
        raw = f.read()
    if len(raw) > MAX_IMPORT_BYTES:
        raise ValueError("文件超过 20 MB 上限，请先拆分或另存为更小的文件。")
    name = os.path.basename(path)
    head = raw[:4096].lstrip()
    if b"BEGIN:VCALENDAR" in raw.upper():
        text = _decode_bytes(raw)
        return parse_ics(text, ref=name)
    if head.lower().startswith(b"from ") or b"mime-version" in raw[:4096].lower() or \
            re.search(rb"^content-type:\s*multipart", raw[:4096], re.I | re.M):
        return parse_eml(raw, ref=name)
    return parse_text(_decode_bytes(raw), ref=name)


def _decode_bytes(raw: bytes) -> str:
    if raw[:3] == b"\xef\xbb\xbf":
        raw = raw[3:]
    for enc in ("utf-8", "gb18030", "utf-16"):
        try:
            return raw.decode(enc)
        except Exception:
            continue
    return raw.decode("utf-8", "replace")


def events_to_ics(events: List[Dict[str, Any]]) -> str:
    """导出标准 .ics：定时事件用 UTC，全天事件用 VALUE=DATE。"""
    lines = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//Timely//CN",
             "CALSCALE:GREGORIAN", "METHOD:PUBLISH"]
    for ev in events:
        st = from_iso(ev.get("start"))
        if not st:
            continue
        en = from_iso(ev.get("end")) or (st + timedelta(hours=1))
        uid = f"sched-{ev.get('id', 0)}-{st.strftime('%Y%m%d%H%M')}@local"
        if ev.get("all_day"):
            end_date = en.date()
            if en.time() != time(0, 0):
                end_date += timedelta(days=1)
            if end_date <= st.date():
                end_date = st.date() + timedelta(days=1)
            dtstart = "DTSTART;VALUE=DATE:" + st.strftime("%Y%m%d")
            dtend = "DTEND;VALUE=DATE:" + end_date.strftime("%Y%m%d")
        else:
            dtstart = "DTSTART:" + st.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
            dtend = "DTEND:" + en.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        lines += [
            "BEGIN:VEVENT",
            f"UID:{uid}",
            "DTSTAMP:" + datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ"),
            dtstart,
            dtend,
            "SUMMARY:" + _ics_escape(ev.get("title") or ""),
            "LOCATION:" + _ics_escape(ev.get("location") or ""),
        ]
        if ev.get("link"):
            link = clean_link(ev.get("link"))
            if link:
                lines.append("URL:" + link)
        desc_bits = []
        if ev.get("organizer"):
            desc_bits.append("召集人: " + ev["organizer"])
        if ev.get("attendees"):
            desc_bits.append("参会人: " + ev["attendees"])
        if ev.get("note"):
            desc_bits.append(ev["note"])
        if desc_bits:
            lines.append("DESCRIPTION:" + _ics_escape("\n".join(desc_bits)))
        lines.append("END:VEVENT")
    lines.append("END:VCALENDAR")
    body = "\r\n".join(_fold70(l) for l in lines) + "\r\n"
    return body


# ---------------------------------------------------------------------------
# 日历发布（本地 ICS 订阅）
# ---------------------------------------------------------------------------

PUBLISH_FILE_NAME = "订阅日历.ics"
PUBLISH_PAST_DAYS = 7
PUBLISH_FUTURE_DAYS = 180
PUBLISH_TTL = "PT1H"


def default_publish_path() -> str:
    return os.path.join(data_dir(), PUBLISH_FILE_NAME)


def publish_config(store: "Store") -> Dict[str, Any]:
    """读取发布配置；未设置时给出安全默认值。"""
    def _int(key: str, dflt: int) -> int:
        try:
            return max(0, min(3650, int(store.get_setting(key, str(dflt)))))
        except (TypeError, ValueError):
            return dflt

    target = (store.get_setting("publish_path", "") or "").strip()
    return {
        "enabled": store.get_setting("publish_enabled", "0") == "1",
        "path": target or default_publish_path(),
        "past_days": _int("publish_past_days", PUBLISH_PAST_DAYS),
        "future_days": _int("publish_future_days", PUBLISH_FUTURE_DAYS),
    }


def publish_events(store: "Store", now: Optional[datetime] = None,
                   past_days: int = PUBLISH_PAST_DAYS,
                   future_days: int = PUBLISH_FUTURE_DAYS) -> List[Dict[str, Any]]:
    """取发布范围内的未完成日程：不含已取消/已完成，不含时间阻断。"""
    now = now or datetime.now()
    start_day = datetime.combine(now.date() - timedelta(days=past_days), time(0, 0))
    end_day = datetime.combine(now.date() + timedelta(days=future_days), time(0, 0)) + timedelta(days=1)
    evs = store.list_events(start=to_iso(start_day), end=to_iso(end_day),
                            status=STATUS_PENDING, limit=5000)
    return [e for e in evs if e.get("status") == STATUS_PENDING]


def publish_signature(store: "Store", now: Optional[datetime] = None,
                      past_days: int = PUBLISH_PAST_DAYS,
                      future_days: int = PUBLISH_FUTURE_DAYS) -> tuple:
    """发布内容的指纹：窗口、条数、数据变更计数和事件 id 集合。

    只算 (条数, rev) 会在时间窗口滑动而条数不变时误判为“没变化”，
    导致订阅文件保留过期条目、漏掉新进入窗口的条目。
    """
    now = now or datetime.now()
    evs = publish_events(store, now=now, past_days=past_days,
                         future_days=future_days)
    ids = tuple(sorted(int(e.get("id") or 0) for e in evs))
    return (now.date().isoformat(), past_days, future_days, len(evs),
            getattr(store, "rev", 0), ids)


def feed_ics(events: List[Dict[str, Any]], cal_name: str = APP_NAME,
             now: Optional[datetime] = None) -> str:
    """生成订阅用 ICS：UID 稳定（按条目 id），带刷新周期与最后修改时间。"""
    now = now or datetime.now()
    stamp = now.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    lines = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//Timely//CN",
             "CALSCALE:GREGORIAN", "METHOD:PUBLISH",
             "X-WR-CALNAME:" + _ics_escape(cal_name),
             f"REFRESH-INTERVAL;VALUE=DURATION:{PUBLISH_TTL}",
             f"X-PUBLISHED-TTL:{PUBLISH_TTL}"]
    for ev in events:
        st = from_iso(ev.get("start"))
        if not st:
            continue
        en = from_iso(ev.get("end"))
        if ev.get("all_day"):
            end_date = (en.date() if en else st.date())
            if en and en.time() != time(0, 0):
                end_date += timedelta(days=1)
            if end_date <= st.date():
                end_date = st.date() + timedelta(days=1)
            dtstart = "DTSTART;VALUE=DATE:" + st.strftime("%Y%m%d")
            dtend = "DTEND;VALUE=DATE:" + end_date.strftime("%Y%m%d")
        else:
            en = en or (st + timedelta(hours=1))
            dtstart = "DTSTART:" + st.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
            dtend = "DTEND:" + en.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")

        lines += ["BEGIN:VEVENT",
                  f"UID:sched-{ev.get('id', 0)}@schedule-assistant",
                  f"DTSTAMP:{stamp}"]
        mod = from_iso(ev.get("updated"))
        if mod:
            lines.append("LAST-MODIFIED:" + mod.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ"))
        lines += [dtstart, dtend,
                  "SUMMARY:" + _ics_escape(ev.get("title") or ""),
                  "STATUS:CONFIRMED"]
        if ev.get("location"):
            lines.append("LOCATION:" + _ics_escape(ev.get("location")))
        link = clean_link(event_link(ev))
        if link:
            lines.append("URL:" + link)
        if ev.get("project"):
            lines.append("CATEGORIES:" + _ics_escape(ev["project"]))
        bits = []
        if ev.get("project"):
            bits.append("项目: " + ev["project"])
        if ev.get("tags"):
            bits.append("标签: " + ev["tags"])
        if ev.get("organizer"):
            bits.append("召集人: " + ev["organizer"])
        if ev.get("attendees"):
            bits.append("参会人: " + ev["attendees"])
        if ev.get("note"):
            bits.append(ev["note"])
        if bits:
            lines.append("DESCRIPTION:" + _ics_escape("\n".join(bits)))
        lines.append("END:VEVENT")
    lines.append("END:VCALENDAR")
    return "\r\n".join(_fold70(l) for l in lines) + "\r\n"


def publish_feed(store: "Store", path: Optional[str] = None,
                 now: Optional[datetime] = None) -> Dict[str, Any]:
    """原子写入订阅文件并回读校验；失败时保留原文件不动。"""
    cfg = publish_config(store)
    target = path or cfg["path"]
    if is_network_path(target):
        raise ValueError("发布路径不能是网络共享，请改选本机目录。")
    evs = publish_events(store, now=now, past_days=cfg["past_days"],
                         future_days=cfg["future_days"])
    text = feed_ics(evs, now=now)
    folder = os.path.dirname(os.path.abspath(target))
    os.makedirs(folder, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".sched_", suffix=".ics.tmp", dir=folder)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, target)
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass
    with open(target, "r", encoding="utf-8") as f:
        back = f.read()
    count = sum(1 for line in back.splitlines() if line.strip() == "BEGIN:VEVENT")
    if count != len(evs):
        raise ValueError(f"回读不一致：写入 {len(evs)} 条，读回 {count} 条")
    stamp = to_iso(datetime.now())
    store.set_setting("publish_last", stamp)
    store.set_setting("publish_last_count", str(len(evs)))
    store.set_setting("publish_last_path", target)
    store.set_setting("publish_last_error", "")
    return {"path": target, "count": len(evs), "stamp": stamp, "size": len(back)}


def _ics_escape(s: str) -> str:
    s = str(s or "").replace("\r\n", "\n").replace("\r", "\n").replace("\x00", "")
    return (s.replace("\\", "\\\\").replace(";", "\\;").replace(",", "\\,")
             .replace("\n", "\\n"))
def _fold70(line: str) -> str:
    if len(line.encode("utf-8")) <= 74:
        return line
    out, buf, size = [], "", 0
    for ch in line:
        b = len(ch.encode("utf-8"))
        if size + b > 73:
            out.append(buf)
            buf, size = " ", 1
        buf += ch
        size += b
    out.append(buf)
    return "\r\n".join(out)


def _csv_safe(value: Any) -> str:
    """防 CSV 公式注入：外部标题/备注以 = + - @ 开头时按文本处理。"""
    text = "" if value is None else str(value)
    if text.lstrip()[:1] in ("=", "+", "-", "@"):
        return "'" + text
    return text


def _atomic_write_text(path: str, text: str, encoding: str = "utf-8") -> None:
    """先写临时文件再原子替换，避免导出失败时把原文件截断。"""
    target = os.path.abspath(path)
    folder = os.path.dirname(target) or os.curdir
    os.makedirs(folder, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".sched_export_", suffix=".tmp", dir=folder)
    try:
        with os.fdopen(fd, "w", encoding=encoding, newline="") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, target)
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass


def export_csv(events: List[Dict[str, Any]], path: str) -> None:
    buf = io.StringIO(newline="")
    w = csv.writer(buf)
    w.writerow(["开始", "结束", "类型", "标题", "项目", "标签", "地点", "会议链接", "召集人", "参会人", "状态", "提醒", "来源", "备注"])
    for ev in events:
        row = [
            ev.get("start") or "", ev.get("end") or "", KIND_LABEL.get(ev.get("kind"), ""),
            ev.get("title") or "", ev.get("project") or "", ev.get("tags") or "",
            ev.get("location") or "", ev.get("link") or "",
            ev.get("organizer") or "", ev.get("attendees") or "",
            STATUS_LABEL.get(ev.get("status"), ""),
            remind_text(ev.get("remind") or ""), ev.get("source") or "", (ev.get("note") or "")[:200],
        ]
        w.writerow([_csv_safe(v) for v in row])
    _atomic_write_text(path, buf.getvalue(), encoding="utf-8-sig")


def export_ics(events: List[Dict[str, Any]], path: str) -> None:
    _atomic_write_text(path, events_to_ics(events))


def status_bucket(ev: Dict[str, Any], now: Optional[datetime] = None) -> str:
    """行样式分桶：overdue 已逾期 / today 今天 / soon 3 天内 / done / normal。"""
    now = now or datetime.now()
    if ev.get("status") == STATUS_DONE:
        return "done"
    if ev.get("status") == STATUS_CANCELLED:
        return "cancel"
    st = from_iso(ev.get("start"))
    if not st:
        return "normal"
    en = from_iso(ev.get("end"))
    # 会议看实际结束时间：跨天/进行中的会议不标逾期
    if (en or st) <= now:
        return "overdue"
    if st.date() == now.date() or (st < now and en and en > now):
        return "today"
    if st < now + timedelta(days=3):
        return "soon"
    return "normal"


def parse_user_dt(s: str, default_date: Optional[date] = None,
                 default_time: Optional[time] = None) -> Optional[datetime]:
    """解析用户手输的时间：2026-11-20 14:00 / 11月20日 14:00 / 明天 9:30 / 14:00。"""
    raw = _norm(s or "").strip()
    if not raw:
        return None
    default_date = default_date or date.today()
    dates = _find_dates(raw)
    times = _find_times(raw)
    # 有月份/日期形状但日期非法（如 Feb 31, 2026 / 2026-02-31）时，不能悄悄落到今天
    if not dates and (EN_MONTH_WORD_RE.search(raw)
                      or any(p.search(raw) for name, p in DATE_PATTERNS
                             if name in ("ymd", "md", "ymd_us"))):
        return None
    d = dates[0]["date"] if dates else default_date
    t = _time_to_dt(d, times[0]) if times else None
    if t is not None:
        return t
    # 只有日期：用默认时刻（默认 09:00）
    if dates:
        return datetime.combine(d, default_time or time(9, 0))
    # 只有时刻
    return None

