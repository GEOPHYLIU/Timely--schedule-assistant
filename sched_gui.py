# -*- coding: utf-8 -*-
# 版权所有 © 2026 小虫
"""Timely —— 界面层（Tkinter）

功能：导入 .ics/.eml/文本会议通知、新建会议与任务、多档提前提醒、
近期任务高亮、编辑/完成/删除、结束重复组、导出 .ics/.csv。仅依赖标准库。
"""

from __future__ import annotations

import ctypes
import logging
import logging.handlers
import os
import queue
import re
import shutil
import sys
import threading
import tkinter as tk
import urllib.parse
import uuid
import webbrowser
from datetime import date, datetime, time, timedelta
from pathlib import Path
from tkinter import filedialog, messagebox, simpledialog, ttk
from tkinter import font as tkfont
from typing import Any, Dict, List, Optional

import sched_core as C

APP_TITLE = "Timely"
VERSION = "1.8.0"
UI_FONT = "Microsoft YaHei UI"
SOUND_NAME = "提示音-Daylily.wav"
HOLIDAY_TEMPLATE_NAME = "节假日安排表-模板.xlsx"
MAX_SOUND_BYTES = 20 * 1024 * 1024
MAX_IMPORT_CANDIDATES = 2000
SOUND_SUFFIXES = (".wav", ".mp3")


def sound_path() -> Path:
    """提示音：优先 exe 同级（方便用户替换），其次打包资源目录，最后源码目录。"""
    base = Path(sys.executable).resolve().parent if getattr(sys, "frozen", False) \
        else Path(__file__).resolve().parent
    for cand in (base / SOUND_NAME, Path(getattr(sys, "_MEIPASS", "")) / SOUND_NAME
                 if getattr(sys, "_MEIPASS", "") else None):
        try:
            if cand is not None and cand.is_file():
                return cand
        except OSError:
            continue
    return base / SOUND_NAME


def holiday_template_path() -> Optional[Path]:
    """节假日表模板随程序放在 exe 同级；找不到再查打包资源目录与源码目录。"""
    candidates: List[Path] = []
    if getattr(sys, "frozen", False):
        candidates.append(Path(sys.executable).resolve().parent / HOLIDAY_TEMPLATE_NAME)
        meipass = getattr(sys, "_MEIPASS", "")
        if meipass:
            candidates.append(Path(meipass) / HOLIDAY_TEMPLATE_NAME)
    else:
        here = Path(__file__).resolve().parent
        candidates.append(here / HOLIDAY_TEMPLATE_NAME)
        candidates.append(here.parent / HOLIDAY_TEMPLATE_NAME)
    for p in candidates:
        try:
            if p.is_file():
                return p
        except OSError:
            continue
    return None

CHIP_LABELS = {"all": "全部", "open": "只看未完成", "alert": "逾期与今天"}
CHIP_KEYS = {v: k for k, v in CHIP_LABELS.items()}

BG = "#F5FBFF"
CARD = "#FFFFFF"
HEADER_BG = "#E8F7FF"
LINE = "#D7EAF8"
TEXT = "#102A43"
SUB = "#5E7D95"
ACCENT = "#0B66D6"
ACCENT_HOVER = "#0957B8"
ACCENT_SOFT = "#E4F0FF"
ACCENT_TEXT = "#0B4C9B"
AQUA = "#00B8C4"
AQUA_DARK = "#006D77"
AQUA_SOFT = "#DFFAFC"
CORAL = "#FF4D57"
RED = "#C1121F"
AMBER = "#9A5B00"

# 列表状态底色：比原来的灰蓝更亮，但仍保证正文对比度
TODAY_BG = "#DFF2FF"
TODAY_FG = "#0B4C9B"
SOON_BG = "#FFF3C4"
SOON_FG = "#805500"
OVERDUE_BG = "#FFE4E6"
DONE_FG = "#8A9BAA"
CANCEL_FG = "#A8B6C2"
CHIP_BG = "#EAF4FC"
MUTED_BG = "#EFF5F9"

# 时间轴画布参数
TL_GUTTER = 52
TL_PX_PER_MIN = 0.62
TL_TOP_PAD = 8
TL_HOUR_H = 60 * TL_PX_PER_MIN


# 复选框指示器小图（16x16 PNG）：clam 主题默认“选中”画成一个叉，这里换成蓝色直角方框 + 白色对勾
CHECK_IMG_OFF = ("iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAYAAAAf8/9hAAAAN0lEQVR42mNgoAaom7bqPzkYxYB5"
                 "G/b/33fqClEYpBbDAJAEsQCkdtSAUQNoYwDFSZmizEQJAAAL/q9bji1NIgAAAABJRU5ErkJggg==")
CHECK_IMG_ON = ("iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAYAAAAf8/9hAAAAk0lEQVR42mNgoAbgTrv2nxxMfwOk"
                "Cm7+T5v/FEyTZcDFR9//g8CSYx9INwCkCQbCpz0mzYDWTa/gmqfseYs9DED+AtkCMx2GQX6GAZjTsRqArBDEBolZNt"
                "+Di4H8Dws8nC6ABRIIgJz94esfMPvBm18YmrGGAbohIAAyBOQSotMBuiEePQ9IT0i4AnTgkzJOAygBAPxC+AsYO440"
                "AAAAAElFTkSuQmCC")
_CHECK_IMG_KEEP: List[Any] = []


def _setup_check_indicator(root: tk.Misc, style: ttk.Style) -> None:
    """把 TCheckbutton 的指示器换成自绘小图（未选=灰框白底，选中=蓝底白勾）。"""
    imgs = getattr(root, "_sched_check_imgs", None)
    if not imgs:
        imgs = (tk.PhotoImage(master=root, data=CHECK_IMG_OFF),
                tk.PhotoImage(master=root, data=CHECK_IMG_ON))
        try:
            setattr(root, "_sched_check_imgs", imgs)
        except Exception:
            pass
        _CHECK_IMG_KEEP.extend(imgs)
    img_off, img_on = imgs
    if "Sched.Checkbutton.indicator" not in style.element_names():
        style.element_create("Sched.Checkbutton.indicator", "image",
                             img_off, ("selected", img_on))
    style.layout("TCheckbutton", [
        ("Checkbutton.padding", {"sticky": "nswe", "children": [
            ("Sched.Checkbutton.indicator", {"side": "left", "sticky": ""}),
            ("Checkbutton.label", {"side": "left", "sticky": "nswe"}),
        ]}),
    ])


# ---------------------------------------------------------------------------
# 通用小部件
# ---------------------------------------------------------------------------

def style_init(root: tk.Misc) -> ttk.Style:
    style = ttk.Style(root)
    try:
        style.theme_use("clam")
    except tk.TclError:
        pass
    style.configure("TButton", font=(UI_FONT, 10), padding=(10, 6), relief="flat",
                    background=CARD, foreground=TEXT, bordercolor=LINE, focusthickness=0)
    style.map("TButton",
              background=[("active", ACCENT_SOFT), ("pressed", "#D3E6FF")],
              foreground=[("disabled", "#9CA3AF")])
    style.configure("Accent.TButton", background=ACCENT, foreground="#FFFFFF",
                    bordercolor=ACCENT)
    style.map("Accent.TButton",
              background=[("active", ACCENT_HOVER), ("pressed", ACCENT_HOVER)],
              foreground=[("disabled", "#C7DBF0")])
    style.configure("Ghost.TButton", background=CARD, foreground=ACCENT, bordercolor=CARD)
    style.map("Ghost.TButton", background=[("active", ACCENT_SOFT)])
    style.configure("Header.TButton", font=(UI_FONT, 9), padding=(7, 4), relief="flat",
                    background=HEADER_BG, foreground=TEXT, bordercolor=LINE, focusthickness=0)
    style.map("Header.TButton",
              background=[("active", ACCENT_SOFT), ("pressed", "#D3E6FF")],
              foreground=[("disabled", "#9CA3AF")])
    style.configure("TEntry", padding=(6, 4), fieldbackground=CARD, bordercolor=LINE,
                    lightcolor=LINE, darkcolor=LINE)
    style.configure("Treeview", background=CARD, fieldbackground=CARD, rowheight=34,
                    font=(UI_FONT, 10), borderwidth=0)
    style.layout("Treeview", [("Treeview.treearea", {"sticky": "nswe"})])
    style.configure("Treeview.Heading", background=ACCENT_SOFT, foreground=ACCENT_TEXT,
                    font=(UI_FONT, 9, "bold"), relief="flat", padding=(6, 6))
    style.map("Treeview.Heading", background=[("active", "#D3E6FF")])
    style.map("Treeview", background=[("selected", ACCENT_SOFT)],
              foreground=[("selected", ACCENT_TEXT)])
    style.configure("TCheckbutton", background=CARD, font=(UI_FONT, 10))
    style.map("TCheckbutton", background=[("active", CARD)])
    try:
        _setup_check_indicator(root, style)
    except tk.TclError:
        pass
    style.configure("TRadiobutton", background=CARD, font=(UI_FONT, 10))
    style.map("TRadiobutton", background=[("active", CARD)])
    style.configure("TSeparator", background=LINE)
    style.configure("Vertical.TScrollbar", gripcount=0, background="#B9D9F0",
                    troughcolor=ACCENT_SOFT, bordercolor=ACCENT_SOFT, lightcolor=ACCENT_SOFT,
                    darkcolor=ACCENT_SOFT, width=9)
    style.map("Vertical.TScrollbar", background=[("active", "#8FC3EA")])
    style.layout("Vertical.TScrollbar", [
        ("Vertical.Scrollbar.trough",
         {"children": [("Vertical.Scrollbar.thumb", {"expand": "1", "sticky": "nswe"})],
          "sticky": "ns"})])
    return style


def card(parent: tk.Misc, **kw) -> tk.Frame:
    return tk.Frame(parent, bg=CARD, highlightbackground=LINE, highlightthickness=1, bd=0, **kw)


def label(parent: tk.Misc, text: str = "", size: int = 10, bold: bool = False,
          fg: str = TEXT, bg: str = CARD, **kw) -> tk.Label:
    f = (UI_FONT, size, "bold") if bold else (UI_FONT, size)
    return tk.Label(parent, text=text, font=f, fg=fg, bg=bg, anchor="w", **kw)


class ScrollArea(tk.Frame):
    """纵向滚动容器：内容超高时出现滚动条，不压缩字段宽度、不裁切内容。"""

    def __init__(self, parent: tk.Misc, bg: str = CARD) -> None:
        super().__init__(parent, bg=bg)
        self.columnconfigure(0, weight=1)
        self.rowconfigure(0, weight=1)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0, bd=0, takefocus=0)
        self.canvas.grid(row=0, column=0, sticky="nsew")
        self.vsb = ttk.Scrollbar(self, orient="vertical", style="Vertical.TScrollbar",
                                 command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=self._on_yview)
        self.body = tk.Frame(self.canvas, bg=bg)
        self._win = self.canvas.create_window((0, 0), window=self.body, anchor="nw")
        self._need_vsb = False
        self.body.bind("<Configure>", self._sync_region)
        self.canvas.bind("<Configure>", self._sync_width)
        self.canvas.bind("<MouseWheel>", self._wheel)

    def reset(self) -> None:
        self.canvas.yview_moveto(0)

    def bind_wheel(self, root: Optional[tk.Misc] = None) -> None:
        """内容重建后给新控件补滚轮绑定，鼠标停在文字上也能滚。"""
        for w in (root or self.body).winfo_children():
            w.bind("<MouseWheel>", self._wheel, add="+")
            self.bind_wheel(w)

    def _sync_width(self, event) -> None:
        self.canvas.itemconfigure(self._win, width=event.width)
        self._sync_region()

    def _sync_region(self, _event=None) -> None:
        self.canvas.configure(scrollregion=self.canvas.bbox("all") or (0, 0, 0, 0))
        self._toggle_bar(self.body.winfo_reqheight() > self.canvas.winfo_height() + 1)

    def _toggle_bar(self, need: bool) -> None:
        if need == self._need_vsb:
            return
        self._need_vsb = need
        if need:
            self.vsb.grid(row=0, column=1, sticky="ns")
        else:
            self.vsb.grid_remove()

    def _on_yview(self, first, last) -> None:
        self.vsb.set(first, last)
        try:
            full = float(first) <= 0.0 and float(last) >= 1.0
        except ValueError:
            full = True
        self._toggle_bar(not full)

    def _wheel(self, event) -> str:
        if self._need_vsb:
            self.canvas.yview_scroll(-1 if event.delta > 0 else 1, "units")
        return "break"


def menu_button(parent: tk.Misc, text: str, items, accent: bool = False,
                width_hint: int = 0) -> tk.Menubutton:
    """扁平下拉按钮：把同类入口收进一个菜单，省横向空间。

    items 为 (label, command) 列表；accent 走主色样式，其余走浅色样式。
    """
    mb = tk.Menubutton(
        parent, text=text + " ▾", font=(UI_FONT, 9), bd=0, relief="flat",
        padx=10, pady=4, cursor="hand2",
        bg=ACCENT if accent else CARD,
        fg="#FFFFFF" if accent else TEXT,
        activebackground=ACCENT_HOVER if accent else ACCENT_SOFT,
        activeforeground="#FFFFFF" if accent else TEXT,
        highlightthickness=0 if accent else 1,
        highlightbackground=LINE, highlightcolor=LINE)
    menu = tk.Menu(mb, tearoff=0, font=(UI_FONT, 9))
    for label_txt, cmd in items:
        menu.add_command(label=label_txt, command=cmd)
    mb.configure(menu=menu)
    return mb


# 弹窗统一规格：内容需要多大就开多大，但不超出屏幕可用区
DIALOG_MAX_H_MARGIN = 96   # 任务栏 + 标题栏 + 边距
DIALOG_MAX_W_MARGIN = 24


def _protocol_installed(name: str) -> bool:
    """检查 Windows 是否注册了可用的自定义协议（有 URL Protocol 值才算）。"""
    if os.name != "nt":
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CLASSES_ROOT, name) as k:
            winreg.QueryValueEx(k, "URL Protocol")
        return True
    except OSError:
        return False


def _host_eq(host: str, domain: str) -> bool:
    return host == domain or host.endswith("." + domain)


def teams_join_uri(url: str) -> str:
    """把 Teams 新式 /meet/<会议号> 链接转成客户端可直接入会的 web+msteams 链接。

    浏览器打开官方会议链接时，Teams 的 launcher 页面就是通过 AppUriHandler 把
    web+msteams:/meet/<ID>?p=密码&anon=true&deeplinkId=…&launchAgent=join_launcher
    &type=meet&directDl=true&msLaunch=true&enableMobilePage=true&fqdn=… 交给新版
    Teams 客户端，客户端才会进入“会议加入”页；直接传 msteams://…/_#/meet/… 只会停在
    主界面（“事件”页）。链接格式与官方 launcher 一致，deeplinkId 每次随机生成。
    需要系统已注册 msteams 与 web+msteams 协议，否则返回空串。
    """
    try:
        p = urllib.parse.urlparse(url)
    except ValueError:
        return ""
    host = (p.netloc or "").lower().split(":")[0]
    if not (_host_eq(host, "teams.microsoft.com") or _host_eq(host, "teams.live.com")):
        return ""
    if "://" not in url or not (p.path or "").startswith("/meet/"):
        return ""
    if not (_protocol_installed("msteams") and _protocol_installed("web+msteams")):
        return ""
    qs = urllib.parse.parse_qsl(p.query, keep_blank_values=True)
    have = {k.lower() for k, _ in qs}
    extra = [
        ("anon", "true"),
        ("deeplinkId", str(uuid.uuid4())),
        ("launchAgent", "join_launcher"),
        ("type", "meet"),
        ("directDl", "true"),
        ("msLaunch", "true"),
        ("enableMobilePage", "true"),
        ("fqdn", host),
    ]
    for k, v in extra:
        if k.lower() not in have:
            qs.append((k, v))
    return "web+msteams:" + p.path + "?" + urllib.parse.urlencode(qs)


def app_url_for(url: str) -> str:
    """Teams / Zoom 网页链接转成桌面应用链接；未安装返回空串。"""
    try:
        p = urllib.parse.urlparse(url)
    except ValueError:
        return ""
    host = (p.netloc or "").lower().split(":")[0]
    if _host_eq(host, "teams.microsoft.com") or _host_eq(host, "teams.live.com"):
        # 经典 /l/meetup-join/… 链接走 msteams:// 直达；
        # 新式 /meet/<会议号> 链接走浏览器同款 web+msteams:/meet/… 入会链接，
        # 两种都由 Teams 客户端直接打开“会议加入”页。
        if not _protocol_installed("msteams") or "://" not in url:
            return ""
        if p.path.startswith("/l/"):
            return "msteams://" + url.split("://", 1)[1]
        if p.path.startswith("/meet/"):
            return teams_join_uri(url)
        return ""
    if (_host_eq(host, "meeting.dingtalk.com") or _host_eq(host, "meeting.dingtalk.io")):
        # 钉钉会议官方客户端跳转协议（钉钉开放平台“统一跳转协议”）：
        # 在钉钉客户端内打开入会链接，客户端内再进入会议。
        if _protocol_installed("dingtalk") and "://" in url and \
                (p.path.startswith("/j/") or p.path.startswith("/app")):
            return "dingtalk://dingtalkclient/page/link?url=" + urllib.parse.quote(url, safe="")
    if (_host_eq(host, "zoom.us") or _host_eq(host, "zoom.com.cn")) and p.path.startswith("/j/"):
        if _protocol_installed("zoommtg"):
            parts = p.path.split("/")
            if len(parts) > 2 and parts[2]:
                conf = urllib.parse.quote(parts[2], safe="")
                pwd = (urllib.parse.parse_qs(p.query).get("pwd") or [""])[0]
                out = f"zoommtg://zoom.us/join?action=join&confno={conf}"
                if pwd:
                    out += "&pwd=" + urllib.parse.quote(pwd, safe="")
                return out
    return ""


def open_url(url: str, browser_only: bool = False) -> bool:
    """优先唤起已安装的会议客户端，失败则交给默认浏览器；browser_only 强制走浏览器。"""
    u = (url or "").strip()
    if not u or not re.match(r"^https?://", u, re.I):
        return False
    app_link = "" if browser_only else app_url_for(u)
    targets = ([app_link] if app_link else []) + [u]
    for target in targets:
        try:
            if os.name == "nt":
                import ctypes
                # 返回码 >32 才算真的交给系统打开；处理器失效时继续回退浏览器
                rc = ctypes.windll.shell32.ShellExecuteW(None, "open", target, None, None, 1)
                if rc > 32:
                    return True
                continue
            startfile = getattr(os, "startfile", None)
            if startfile:
                startfile(target)
            else:
                webbrowser.open(target)
            return True
        except Exception:
            continue
    return False


def open_uri(url: str) -> bool:
    """打开任意协议链接：http(s) 走浏览器/会议客户端，wemeet 这类应用协议交给系统。"""
    u = (url or "").strip()
    if not u:
        return False
    if re.match(r"^https?://", u, re.I):
        return open_url(u)
    try:
        if os.name == "nt":
            import ctypes
            return ctypes.windll.shell32.ShellExecuteW(None, "open", u, None, None, 1) > 32
        startfile = getattr(os, "startfile", None)
        if startfile:
            startfile(u)
        else:
            webbrowser.open(u)
        return True
    except Exception:
        return False


def _copy_text(win: tk.Misc, text: str) -> None:
    try:
        win.clipboard_clear()
        win.clipboard_append(text or "")
        win.update_idletasks()
    except tk.TclError:
        pass


def _copy_hint(win: tk.Misc, jm: Dict[str, Any]) -> None:
    """复制会议号，打开平台加入页（有的话），并说清楚接下来怎么用它入会。"""
    code = jm.get("code") or ""
    if not code:
        return
    key = jm.get("key") or "tencent"
    name = jm.get("platform") or "会议"
    pwd = jm.get("pwd") or ""
    hint = jm.get("hint") or "请打开客户端「加入会议」粘贴会议号。"
    page = (jm.get("page") or "").strip()
    _copy_text(win, code)
    if page and re.match(r"^https?://", page, re.I):
        open_url(page)
    messagebox.showinfo(
        APP_TITLE,
        "".join([name, " 会议号 ", C.code_text(code, key),
                 "（密码 " + pwd + "）" if pwd else "", " 已复制。\n", hint]),
        parent=win)


def try_join_mode(win: tk.Misc, jm: Dict[str, Any], mode: Dict[str, Any]) -> bool:
    """按指定方式入会，成功返回 True。

    app     客户端协议直达（没装客户端则跳过）
    web     会议号拼出的网页入会
    browser 强制用默认浏览器打开链接
    link    邀请原链接（有客户端就交给客户端）
    copy    复制会议号 + 提示后续步骤
    """
    key = mode.get("key") or ""
    url = (mode.get("url") or "").strip()
    if key == "app":
        app = mode.get("app") or ""
        if app and not _protocol_installed(app):
            return False
        target = url
        if re.match(r"^https?://", url, re.I):
            target = app_url_for(url)
        return bool(target) and open_uri(target)
    if key == "web":
        return bool(url) and open_url(url, browser_only=True)
    if key == "browser":
        return bool(url) and open_url(url, browser_only=True)
    if key == "link":
        # 腾讯会议链接 + 备注含会议号：装了客户端先走 wemeet:// 直达，失败再开原链接
        app = mode.get("app") or ""
        app_url = mode.get("app_url") or ""
        if app_url and app and _protocol_installed(app) and open_uri(app_url):
            return True
        return bool(url) and open_url(url)
    if key == "copy":
        _copy_hint(win, jm)
        return True
    return False


def join(win: tk.Misc, jm: Dict[str, Any], mode: Dict[str, Any]) -> None:
    """按选定方式入会；打不开就依次退回清单里的其它方式，全失败时复制会议号。"""
    modes = jm.get("modes") or []
    first = mode
    order = [first] + [m for m in modes if m is not first and m != first]
    for m in order:
        if try_join_mode(win, jm, m):
            return
    if jm.get("code"):
        _copy_hint(win, jm)
        return
    messagebox.showwarning(APP_TITLE, "链接无法打开，请检查默认浏览器或会议客户端。",
                           parent=win)


def open_join(win: tk.Misc, target: Dict[str, Any]) -> None:
    """打开会议入口：有链接用链接；只有会议号时先试客户端协议，再试网页，最后复制会议号。"""
    url = (target.get("url") or "").strip()
    web = (target.get("web") or "").strip()
    page = (target.get("page") or "").strip()
    code = target.get("code") or ""
    pwd = target.get("pwd") or ""
    app = target.get("app") or ""
    key = target.get("key") or "tencent"
    name = target.get("platform") or "会议"
    hint = target.get("hint") or ""
    if not url and not web and not code:
        return
    if url and (not app or _protocol_installed(app)):
        if open_uri(url):
            return
    if web and open_url(web):
        return
    if code:
        _copy_text(win, code)
        if page:
            open_url(page)
        tail = hint or "请打开客户端「加入会议」粘贴会议号。"
        messagebox.showinfo(
            APP_TITLE,
            "".join([name, " 会议号 ", C.code_text(code, key),
                     "（密码 " + pwd + "）" if pwd else "", " 已复制。\n", tail]),
            parent=win)
        return
    messagebox.showwarning(APP_TITLE, "链接无法打开，请检查默认浏览器或会议客户端。",
                           parent=win)


# 详情栏里“其它入会方式”的短按钮文案
_MODE_SHORT = {
    "app": "客户端",
    "web": "浏览器加入",
    "browser": "浏览器加入",
    "link": "链接",
    "copy": "复制会议号",
}


def available_modes(modes: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """过滤不可用或与主按钮重复的入会方式，并保证清单里仍有一个首选方式。

    - “客户端”方式只在本机装了对应客户端时保留；
    - 有链接的日程，主按钮“加入会议”已经会优先唤起客户端（Zoom/Teams 协议，或
      腾讯会议备注里有会议号时的 wemeet://），失败或没装就退回浏览器，因此不再
      单列客户端按钮；本机没有可用客户端时，“浏览器加入”按钮与主按钮完全重复，
      也一并省掉（只留一个“加入会议”）。
    """
    out = [dict(m) for m in (modes or [])
           if m.get("key") != "app" or not m.get("app") or _protocol_installed(m["app"])]
    link_mode = next((m for m in out if m.get("key") == "link"), None)
    if link_mode:
        out = [m for m in out if m.get("key") != "app"]
        app = link_mode.get("app") or ""
        has_client = bool(app_url_for(link_mode.get("url") or "")) or bool(
            link_mode.get("app_url") and app and _protocol_installed(app))
        if not has_client:
            out = [m for m in out if m.get("key") != "browser"]
    if out and not any(m.get("primary") for m in out):
        out[0]["primary"] = True
    return out


def primary_join_text(ev: Dict[str, Any], target: Dict[str, Any],
                      primary: Optional[Dict[str, Any]]) -> str:
    """按首选方式决定主按钮文案，详情栏和提醒弹窗口径保持一致。"""
    key = (primary or {}).get("key") or ""
    if key == "copy":
        return "复制会议号"
    if key == "browser":
        return "浏览器加入"
    if ev.get("kind") == C.KIND_MEETING or target.get("code") \
            or C.link_is_meeting(target.get("url") or ""):
        return "加入会议"
    return "打开链接"


def short_url(url: str, limit: int = 48) -> str:
    u = (url or "").strip()
    if len(u) <= limit:
        return u
    try:
        p = urllib.parse.urlparse(u)
        scheme = p.scheme or "https"
        host = p.netloc
        tail = (p.path or "").rstrip("/").split("/")[-1]
        short = f"{scheme}://{host}/…{tail}" if tail else f"{scheme}://{host}/…"
    except ValueError:
        short = u[: limit - 1] + "…"
    return short if len(short) <= limit else short[: limit - 1] + "…"


def _work_area(win: tk.Misc) -> tuple:
    """取窗口所在显示器的可用工作区 (x, y, w, h)；失败回退主屏。"""
    sw, sh = win.winfo_screenwidth(), win.winfo_screenheight()
    if os.name != "nt":
        return 0, 0, sw, sh - 48
    try:
        import ctypes
        from ctypes import wintypes

        class RECT(ctypes.Structure):
            _fields_ = [("left", wintypes.LONG), ("top", wintypes.LONG),
                        ("right", wintypes.LONG), ("bottom", wintypes.LONG)]

        class MONITORINFO(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.DWORD), ("rcMonitor", RECT),
                        ("rcWork", RECT), ("dwFlags", wintypes.DWORD)]

        hmon = ctypes.windll.user32.MonitorFromWindow(int(win.winfo_id()), 2)
        info = MONITORINFO()
        info.cbSize = ctypes.sizeof(MONITORINFO)
        if ctypes.windll.user32.GetMonitorInfoW(hmon, ctypes.byref(info)):
            r = info.rcWork
            return r.left, r.top, r.right - r.left, r.bottom - r.top
    except Exception:
        pass
    return 0, 0, sw, sh - 48


def _virtual_screen(win: tk.Misc) -> tuple:
    """整个虚拟桌面边界 (x, y, w, h)，允许副屏坐标为负。"""
    sw, sh = win.winfo_screenwidth(), win.winfo_screenheight()
    if os.name == "nt":
        try:
            import ctypes
            u = ctypes.windll.user32
            x, y = u.GetSystemMetrics(76), u.GetSystemMetrics(77)
            w, h = u.GetSystemMetrics(78), u.GetSystemMetrics(79)
            if w > 0 and h > 0:
                return x, y, w, h
        except Exception:
            pass
    return 0, 0, sw, sh


def fit_dialog(win: tk.Toplevel, app: Optional[tk.Misc] = None,
               pref_w: Optional[int] = None, pref_h: Optional[int] = None,
               min_w: int = 520, min_h: int = 340) -> None:
    """按内容请求尺寸开窗，限制在所在显示器工作区内，并相对主窗口居中。"""
    win.update_idletasks()
    req_w = int(pref_w or win.winfo_reqwidth())
    req_h = int(pref_h or win.winfo_reqheight())
    wx, wy, ww, wh = _work_area(app if app is not None else win)
    max_w = max(360, ww - DIALOG_MAX_W_MARGIN)
    max_h = max(320, wh - 16)
    w = min(max(req_w, min(min_w, max_w)), max_w)
    h = min(max(req_h, min(min_h, max_h)), max_h)
    win.minsize(min(min_w, max_w), min(min_h, max_h))
    win.geometry(f"{w}x{h}")
    win.update_idletasks()
    if app is not None and app.winfo_ismapped():
        x = app.winfo_rootx() + (app.winfo_width() - w) // 2
        y = app.winfo_rooty() + (app.winfo_height() - h) // 3
    else:
        x, y = wx + (ww - w) // 2, wy + (wh - h) // 3
    x = max(wx + 8, min(x, wx + ww - w - 8))
    y = max(wy + 8, min(y, wy + wh - h - 8))
    win.geometry(f"{w}x{h}+{x}+{y}")


# ---------------------------------------------------------------------------
# 系统托盘（Windows；初始化失败回退为普通关闭，不影响主流程）
# ---------------------------------------------------------------------------

WM_USER = 0x0400
WM_QUIT = 0x0012
WM_LBUTTONUP = 0x0202
WM_RBUTTONUP = 0x0205
NIM_ADD = 0
NIM_DELETE = 2
NIF_ICON = 0x02
NIF_MESSAGE = 0x01
NIF_TIP = 0x04
IMAGE_ICON = 1
LR_LOADFROMFILE = 0x0010
LR_DEFAULTSIZE = 0x0040
TPM_RETURNCMD = 0x0100
TPM_RIGHTBUTTON = 0x02
MF_STRING = 0x0000
MF_SEPARATOR = 0x0800
HWND_MESSAGE = -3
IDI_APPLICATION = 32512

WNDPROC = ctypes.WINFUNCTYPE(ctypes.c_ssize_t, ctypes.c_void_p, ctypes.c_uint,
                              ctypes.c_void_p, ctypes.c_void_p)


class POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]


class MSG(ctypes.Structure):
    _fields_ = [("hwnd", ctypes.c_void_p), ("message", ctypes.c_uint),
                ("wParam", ctypes.c_void_p), ("lParam", ctypes.c_void_p),
                ("time", ctypes.c_ulong), ("pt", POINT)]


class NOTIFYICONDATAW(ctypes.Structure):
    _fields_ = [("cbSize", ctypes.c_uint), ("hWnd", ctypes.c_void_p),
                ("uID", ctypes.c_uint), ("uFlags", ctypes.c_uint),
                ("uCallbackMessage", ctypes.c_uint), ("hIcon", ctypes.c_void_p),
                ("szTip", ctypes.c_wchar * 128), ("uVersion", ctypes.c_uint),
                ("szInfo", ctypes.c_wchar * 256), ("uTimeout", ctypes.c_uint),
                ("szInfoTitle", ctypes.c_wchar * 64), ("dwInfoFlags", ctypes.c_uint),
                ("hBalloonIcon", ctypes.c_void_p)]


class WNDCLASSW(ctypes.Structure):
    _fields_ = [("style", ctypes.c_uint), ("lpfnWndProc", WNDPROC),
                ("cbClsExtra", ctypes.c_int), ("cbWndExtra", ctypes.c_int),
                ("hInstance", ctypes.c_void_p), ("hIcon", ctypes.c_void_p),
                ("hCursor", ctypes.c_void_p), ("hbrBackground", ctypes.c_void_p),
                ("lpszMenuName", ctypes.c_wchar_p), ("lpszClassName", ctypes.c_wchar_p)]


class TrayIcon:
    """后台线程持有消息窗与托盘图标；动作经回调交回界面线程处理。"""

    def __init__(self, on_action, tooltip: str, icon_path: str = ""):
        self.on_action = on_action
        self.tooltip = tooltip
        self.icon_path = icon_path
        self._running = False
        self.ready = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self.hwnd = None
        self.hicon = None
        self._callback = WM_USER + 1
        self._icon_added = False
        self._taskbar_created = 0
        self._wnd_proc = WNDPROC(self._wnd_proc)
        self._user32 = ctypes.windll.user32
        self._kernel32 = ctypes.windll.kernel32
        self._shell32 = ctypes.windll.shell32
        self._setup_win32()

    def _setup_win32(self) -> None:
        u = self._user32
        u.DefWindowProcW.restype = ctypes.c_ssize_t
        u.DefWindowProcW.argtypes = [ctypes.c_void_p, ctypes.c_uint,
                                     ctypes.c_void_p, ctypes.c_void_p]
        u.CreateWindowExW.restype = ctypes.c_void_p
        u.CreateWindowExW.argtypes = [ctypes.c_uint, ctypes.c_wchar_p, ctypes.c_wchar_p,
                                      ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                      ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
                                      ctypes.c_void_p, ctypes.c_void_p]
        self._kernel32.GetModuleHandleW.restype = ctypes.c_void_p
        u.LoadImageW.restype = ctypes.c_void_p
        u.LoadImageW.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_uint,
                                 ctypes.c_int, ctypes.c_int, ctypes.c_uint]
        u.LoadIconW.restype = ctypes.c_void_p
        u.LoadIconW.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p]
        self._shell32.Shell_NotifyIconW.argtypes = [ctypes.c_uint, ctypes.POINTER(NOTIFYICONDATAW)]
        self._shell32.Shell_NotifyIconW.restype = ctypes.c_int
        # 资源管理器重启后会广播 TaskbarCreated，收到后要重新注册图标
        u.RegisterWindowMessageW.restype = ctypes.c_uint
        self._taskbar_created = u.RegisterWindowMessageW("TaskbarCreated")
        self._user32.CreatePopupMenu.restype = ctypes.c_void_p
        u.TrackPopupMenu.restype = ctypes.c_int
        u.TrackPopupMenu.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_int,
                                     ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
                                     ctypes.c_void_p]
        u.GetCursorPos.argtypes = [ctypes.POINTER(POINT)]

    def start(self) -> None:
        self._running = True
        self._thread = threading.Thread(target=self._loop, daemon=True, name="tray-icon")
        self._thread.start()
        if not self.ready.wait(1.0):
            raise RuntimeError("托盘窗口初始化超时")
        if not self.hwnd:
            raise RuntimeError("托盘窗口创建失败")
        if not self._icon_added:
            # 注册失败就不能隐藏主窗，否则用户找不到窗口
            raise RuntimeError("托盘图标注册失败")

    def stop(self) -> None:
        self._running = False
        if self.hwnd:
            self._user32.PostMessageW(self.hwnd, WM_QUIT, 0, 0)
        if self._thread:
            self._thread.join(1.5)

    def _loop(self) -> None:
        hinst = self._kernel32.GetModuleHandleW(None)
        wc = WNDCLASSW()
        wc.lpfnWndProc = self._wnd_proc
        wc.hInstance = hinst
        wc.lpszClassName = "TimelyTrayWnd"
        self._user32.RegisterClassW(ctypes.byref(wc))
        self.hwnd = self._user32.CreateWindowExW(
            # 必须是顶层隐藏窗口（不能是 HWND_MESSAGE），否则收不到
            # 资源管理器重启时广播的 TaskbarCreated
            0x00000080, wc.lpszClassName, "TimelyTray", 0, 0, 0, 0, 0,
            None, None, hinst, None)
        if not self.hwnd:
            self.ready.set()
            return
        self._add_icon()
        self.ready.set()
        msg = MSG()
        while self._running:
            if self._user32.GetMessageW(ctypes.byref(msg), None, 0, 0) <= 0:
                break
            self._user32.TranslateMessage(ctypes.byref(msg))
            self._user32.DispatchMessageW(ctypes.byref(msg))
        self._remove_icon()
        self._user32.DestroyWindow(self.hwnd)
        self.hwnd = None

    def _add_icon(self) -> bool:
        hicon = self._user32.LoadImageW(
            0, self.icon_path, IMAGE_ICON, 0, 0, LR_LOADFROMFILE | LR_DEFAULTSIZE)
        if not hicon:
            hicon = self._user32.LoadIconW(0, IDI_APPLICATION)
        self.hicon = hicon
        nid = NOTIFYICONDATAW()
        nid.cbSize = ctypes.sizeof(nid)
        nid.hWnd = self.hwnd
        nid.uID = 1
        nid.uFlags = NIF_ICON | NIF_MESSAGE | NIF_TIP
        nid.uCallbackMessage = self._callback
        nid.hIcon = self.hicon
        nid.szTip = self.tooltip[:127]
        self._icon_added = bool(self._shell32.Shell_NotifyIconW(NIM_ADD, ctypes.byref(nid)))
        return self._icon_added

    def _remove_icon(self) -> None:
        if self.hwnd:
            nid = NOTIFYICONDATAW()
            nid.cbSize = ctypes.sizeof(nid)
            nid.hWnd = self.hwnd
            nid.uID = 1
            self._shell32.Shell_NotifyIconW(NIM_DELETE, ctypes.byref(nid))
        self._icon_added = False
        if self.hicon:
            self._user32.DestroyIcon(self.hicon)
            self.hicon = None

    def _popup_menu(self) -> None:
        pt = POINT()
        self._user32.GetCursorPos(ctypes.byref(pt))
        menu = self._user32.CreatePopupMenu()
        if not menu:
            return
        self._user32.AppendMenuW(menu, MF_STRING, 1, "显示主窗口")
        self._user32.AppendMenuW(menu, MF_SEPARATOR, 0, "")
        self._user32.AppendMenuW(menu, MF_STRING, 2, "退出程序")
        self._user32.SetForegroundWindow(self.hwnd)
        cmd = self._user32.TrackPopupMenu(
            menu, TPM_RETURNCMD | TPM_RIGHTBUTTON, pt.x, pt.y, 0, self.hwnd, None)
        self._user32.DestroyMenu(menu)
        if cmd == 1:
            self.on_action("show")
        elif cmd == 2:
            self.on_action("quit")

    def _wnd_proc(self, hwnd, msg, wparam, lparam):
        if self._taskbar_created and msg == self._taskbar_created:
            # 资源管理器重启后旧图标已失效，重新注册
            self._remove_icon()
            self._add_icon()
            return 0
        if msg == self._callback:
            if lparam == WM_LBUTTONUP:
                self.on_action("show")
            elif lparam == WM_RBUTTONUP:
                self._popup_menu()
            return 0
        return self._user32.DefWindowProcW(hwnd, msg, wparam, lparam)


# ---------------------------------------------------------------------------
# 主窗口
# ---------------------------------------------------------------------------

class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.store = C.Store()
        try:
            self.store.drop_redundant_reminders()
        except Exception:
            logging.exception("drop redundant reminders failed")
        self.filter_key = "today"
        self.row_map: Dict[str, Dict[str, Any]] = {}
        self.popups: Dict[int, Any] = {}
        self.missed_popup: Optional[tk.Toplevel] = None
        self.timeline_win: Optional["TimelineWindow"] = None
        self.queue: "queue.Queue[Dict[str, Any]]" = queue.Queue()
        self.stop_event = threading.Event()
        self.tray = None
        self._tray_ready = False
        self._search_text = ""
        self._publish_sig = None
        self._publish_checked = datetime.min
        self.project_var = tk.StringVar(value="全部")
        self.tag_var = tk.StringVar(value="全部")

        self.title(APP_TITLE)
        self.configure(bg=BG)
        self.minsize(820, 520)
        self._restore_geometry()
        self._set_icon()
        self._init_tray()

        style_init(self)
        self._build()
        self._bind_keys()
        self.refresh()
        self._start_scheduler()
        self.after(700, self._poll_queue)
        self.after(30000, self._tick_status)
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    # -- 外观 ---------------------------------------------------------------
    def _restore_geometry(self) -> None:
        vx, vy, vw, vh = _virtual_screen(self)
        self.minsize(min(820, max(vw - 40, 360)),
                     min(520, max(vh - DIALOG_MAX_H_MARGIN, 320)))
        geo = self.store.get_setting("geometry", "")
        m = re.match(r"(\d+)x(\d+)(?:\+(-?\d+)\+(-?\d+))?", geo or "")
        if not m:
            self.geometry("820x560")
            return
        w = min(max(int(m.group(1)), 820), max(vw - 40, 360))
        h = min(max(int(m.group(2)), 520), max(vh - DIALOG_MAX_H_MARGIN, 320))
        if m.group(3) is not None:
            # 按整个虚拟桌面夹取，副屏在左侧/上方（负坐标）也能恢复原位
            x = min(max(int(m.group(3)), vx), max(vx + vw - w, vx))
            y = min(max(int(m.group(4)), vy), max(vy + vh - h - 48, vy))
            self.geometry(f"{w}x{h}+{x}+{y}")
        else:
            self.geometry(f"{w}x{h}")

    def _set_icon(self) -> None:
        try:
            base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
            ico = os.path.join(base, "app.ico")
            if os.path.exists(ico):
                self.iconbitmap(ico)
                self.iconbitmap(default=ico)  # 子窗口（提醒弹窗）沿用同一图标
        except Exception:
            pass

    @staticmethod
    def _icon_path() -> str:
        base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
        ico = os.path.join(base, "app.ico")
        return ico if os.path.exists(ico) else ""

    def _init_tray(self) -> None:
        try:
            self.tray = TrayIcon(lambda action: self.queue.put({"kind": "tray", "action": action}),
                                 APP_TITLE, self._icon_path())
            self.tray.start()
            self._tray_ready = True
        except Exception:
            logging.exception("tray init failed")
            if self.tray is not None:
                try:
                    self.tray.stop()
                except Exception:
                    logging.exception("tray stop failed")
            self.tray = None
            self._tray_ready = False

    def _bind_keys(self) -> None:
        self.bind("<F5>", lambda e: self.refresh())
        self.bind("<Control-n>", lambda e: self.new_meeting())
        self.bind("<Control-t>", lambda e: self.new_task())
        self.bind("<Control-q>", lambda e: self.quick_add())
        self.bind("<Control-i>", lambda e: self.import_files())
        self.bind("<Control-f>", lambda e: self.search_entry.focus_set())
        self.bind("<Control-l>", lambda e: self.open_timeline())
        self.bind("<Delete>", lambda e: self.delete_selected())

    def _build(self) -> None:
        self.columnconfigure(0, weight=1)
        self.rowconfigure(1, weight=1)

        # 顶部
        header = tk.Frame(self, bg=HEADER_BG, height=66)
        header.grid(row=0, column=0, sticky="ew")
        header.grid_propagate(False)
        header.columnconfigure(1, weight=1)
        tk.Frame(header, bg=ACCENT, height=4).grid(
            row=0, column=0, columnspan=2, sticky="ew")

        brand = tk.Frame(header, bg=HEADER_BG)
        brand.grid(row=1, column=0, padx=(16, 10), pady=6, sticky="w")
        label(brand, APP_TITLE, 14, True, ACCENT_TEXT, HEADER_BG).pack(anchor="w")
        label(brand, "会议与任务 · 到点提醒 · 版权所有©小虫", 9, False,
              AQUA_DARK, HEADER_BG).pack(anchor="w")

        btns = tk.Frame(header, bg=HEADER_BG)
        btns.grid(row=1, column=1, sticky="e", padx=(0, 14))
        menu_button(btns, "新建", [
            ("新建会议", self.new_meeting),
            ("新建任务", self.new_task),
            ("快速新建（一句话）", self.quick_add),
        ], accent=True).pack(side="left", padx=(0, 6))
        menu_button(btns, "导入", [
            ("导入通知文件", self.import_files),
            ("粘贴识别", self.paste_notice),
        ]).pack(side="left", padx=(0, 6))
        menu_button(btns, "导出", [
            ("导出为日历（.ics）", lambda: self.export_dialog("ics")),
            ("导出为 CSV 清单", lambda: self.export_dialog("csv")),
        ]).pack(side="left", padx=(0, 6))
        ttk.Button(btns, text="设置", style="Header.TButton",
                   command=self.open_settings).pack(side="left")

        # 主体：左列表 + 右详情
        body = tk.Frame(self, bg=BG)
        body.grid(row=1, column=0, sticky="nsew", padx=14, pady=(10, 6))
        body.columnconfigure(0, weight=1)
        body.rowconfigure(0, weight=1)

        self._build_main(body)
        self._build_detail(body)

        # 状态栏
        status = tk.Frame(self, bg=BG, height=28)
        status.grid(row=2, column=0, sticky="ew", padx=18, pady=(0, 8))
        status.columnconfigure(1, weight=1)
        self.status_left = label(status, "正在准备…", 9, False, SUB, BG)
        self.status_left.grid(row=0, column=0, sticky="w")
        self.status_right = label(status, "", 9, False, SUB, BG)
        self.status_right.grid(row=0, column=1, sticky="e")

    def _build_main(self, parent: tk.Frame) -> None:
        main = card(parent)
        main.grid(row=0, column=0, sticky="nsew", padx=(0, 10))
        main.columnconfigure(0, weight=1)
        main.rowconfigure(3, weight=1)

        head = tk.Frame(main, bg=CARD)
        head.grid(row=0, column=0, sticky="ew", padx=14, pady=(10, 2))
        head.columnconfigure(1, weight=1)
        self.list_title = label(head, "今日", 11, True, ACCENT_TEXT)
        self.list_title.grid(row=0, column=0, sticky="w")
        self.summary = label(head, "", 9, False, SUB)
        self.summary.grid(row=0, column=1, sticky="w", padx=(10, 0))

        search_wrap = tk.Frame(head, bg=CARD, highlightbackground=LINE, highlightthickness=1)
        search_wrap.grid(row=0, column=2, sticky="e")
        label(search_wrap, "搜索", 9, False, SUB).pack(side="left", padx=(6, 2))
        self.search_var = tk.StringVar()
        self.search_entry = ttk.Entry(search_wrap, textvariable=self.search_var, width=15,
                                      style="TEntry")
        self.search_entry.pack(side="left", padx=(0, 4), pady=2)
        self.search_var.trace_add("write", lambda *a: self.refresh())
        self.btn_timeline = tk.Button(head, text="时间轴", font=(UI_FONT, 9), bd=0,
                                      relief="flat", bg=AQUA_SOFT, fg=AQUA_DARK,
                                      activebackground="#C8F6FA", activeforeground=AQUA_DARK,
                                      padx=10, pady=4, cursor="hand2",
                                      command=self.open_timeline)
        self.btn_timeline.grid(row=0, column=3, sticky="e", padx=(7, 0))

        # 视图标签（原左侧栏改为一行标签，给列表让出宽度）
        nav = tk.Frame(main, bg=CARD)
        nav.grid(row=1, column=0, sticky="w", padx=14, pady=(4, 0))
        self.nav: Dict[str, tk.Button] = {}
        for key, text in (("today", "今日"), ("week", "未来 7 天"), ("all", "全部日程"),
                          ("task", "待办任务"), ("done", "已完成")):
            b = tk.Button(nav, text=text, font=(UI_FONT, 9), bd=0, relief="flat",
                          bg=CHIP_BG, fg=SUB, activebackground=ACCENT_SOFT,
                          activeforeground=ACCENT_TEXT, padx=10, pady=4, cursor="hand2",
                          command=lambda k=key: self.set_filter(k))
            b.pack(side="left", padx=(0, 5))
            self.nav[key] = b

        self.filter_bar = tk.Frame(main, bg=CARD)
        self.filter_bar.grid(row=2, column=0, sticky="w", padx=14, pady=(4, 4))
        self.chip_mode = "all"
        label(self.filter_bar, "显示", 9, False, SUB).grid(row=0, column=0, sticky="w", padx=(0, 2))
        self.range_var = tk.StringVar(value=CHIP_LABELS["all"])
        self.range_box = ttk.Combobox(self.filter_bar, textvariable=self.range_var,
                                      state="readonly", width=9,
                                      values=[CHIP_LABELS[k] for k in ("all", "open", "alert")])
        self.range_box.grid(row=0, column=1, sticky="w")
        self.range_box.bind("<<ComboboxSelected>>",
                            lambda e: self._quick_chip(CHIP_KEYS.get(self.range_var.get(), "all")))

        label(self.filter_bar, "项目", 9, False, SUB).grid(row=0, column=2, sticky="w", padx=(12, 2))
        self.project_box = ttk.Combobox(self.filter_bar, textvariable=self.project_var,
                                        state="readonly", width=12)
        self.project_box.grid(row=0, column=3, sticky="w")
        self.project_box.bind("<<ComboboxSelected>>", lambda e: self.refresh())

        label(self.filter_bar, "标签", 9, False, SUB).grid(row=0, column=4, sticky="w", padx=(10, 2))
        self.tag_box = ttk.Combobox(self.filter_bar, textvariable=self.tag_var,
                                    state="readonly", width=10)
        self.tag_box.grid(row=0, column=5, sticky="w")
        self.tag_box.bind("<<ComboboxSelected>>", lambda e: self.refresh())

        self.btn_batch = menu_button(self.filter_bar, "批量", [
            ("完成选中条目", self.batch_done),
            ("取消选中条目", self.batch_cancel),
            ("删除选中条目", self.batch_delete),
        ])
        self.btn_batch.grid(row=0, column=6, sticky="w", padx=(12, 0))

        self.alert_lbl = label(self.filter_bar, "", 9, False, RED)
        self.alert_lbl.grid(row=1, column=0, columnspan=8, sticky="w", pady=(3, 0))

        cols = ("time", "title", "kind", "place", "status")
        wrap = tk.Frame(main, bg=CARD)
        wrap.grid(row=3, column=0, sticky="nsew", padx=(14, 8), pady=(0, 10))
        wrap.columnconfigure(0, weight=1)
        wrap.rowconfigure(0, weight=1)

        self.tree = ttk.Treeview(wrap, columns=cols, show="headings", selectmode="extended")
        self.tree.heading("time", text="时间")
        self.tree.heading("title", text="主题")
        self.tree.heading("kind", text="类型")
        self.tree.heading("place", text="地点")
        self.tree.heading("status", text="状态")
        self.tree.column("time", width=126, minwidth=112, anchor="w", stretch=False)
        self.tree.column("title", width=228, minwidth=160, anchor="w", stretch=True)
        self.tree.column("kind", width=46, minwidth=44, anchor="center", stretch=False)
        self.tree.column("place", width=104, minwidth=80, anchor="w", stretch=False)
        self.tree.column("status", width=64, minwidth=60, anchor="center", stretch=False)
        self.tree.grid(row=0, column=0, sticky="nsew")

        sb = ttk.Scrollbar(wrap, orient="vertical", command=self.tree.yview)
        sb.grid(row=0, column=1, sticky="ns")
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.bind("<<TreeviewSelect>>", lambda e: self.show_detail())
        self.tree.bind("<Double-1>", lambda e: self.edit_selected())
        self.tree.bind("<Button-3>", self._on_right_click)

        self.tree.tag_configure("today", background=TODAY_BG, foreground=TODAY_FG,
                                font=(UI_FONT, 10, "bold"))
        self.tree.tag_configure("soon", background=SOON_BG, foreground=SOON_FG)
        self.tree.tag_configure("overdue", background=OVERDUE_BG, foreground=RED,
                                font=(UI_FONT, 10, "bold"))
        self.tree.tag_configure("done", foreground=DONE_FG)
        self.tree.tag_configure("cancel", foreground=CANCEL_FG)
        self.tree.tag_configure("normal", foreground=TEXT)

        self.empty_lbl = tk.Label(wrap, text="这个视图还没有条目\n点顶部“新建”或“导入”下拉菜单开始",
                                  font=(UI_FONT, 10), fg=SUB, bg=CARD, justify="center")

        self.menu = tk.Menu(self, tearoff=0, font=(UI_FONT, 9))
        self.menu.add_command(label="编辑", command=self.edit_selected)
        self.menu.add_command(label="结束重复…", command=self.end_series_ui)
        self.menu.add_command(label="标记完成 / 撤销", command=self.toggle_done)
        self.menu.add_separator()
        self.menu.add_command(label="批量完成", command=self.batch_done)
        self.menu.add_command(label="批量取消", command=self.batch_cancel)
        self.menu.add_command(label="批量删除", command=self.batch_delete)
        self.menu.add_separator()
        self.menu.add_command(label="删除", command=self.delete_selected)

    def _build_detail(self, parent: tk.Frame) -> None:
        self.detail = card(parent, width=252)
        self.detail.grid(row=0, column=1, sticky="ns")
        self.detail.grid_propagate(False)
        self.detail.columnconfigure(0, weight=1)

        head = tk.Frame(self.detail, bg=CARD)
        head.grid(row=0, column=0, sticky="ew", padx=14, pady=(12, 2))
        label(head, "详情", 10, True, ACCENT_TEXT).pack(anchor="w")

        # 信息区可滚动：参会人、备注再长也不压缩、不裁切
        self.detail_scroll = ScrollArea(self.detail, bg=CARD)
        self.detail_scroll.grid(row=1, column=0, sticky="nsew", padx=(14, 4), pady=(0, 4))
        self.detail.rowconfigure(1, weight=1)
        self.detail_body = self.detail_scroll.body
        # 键名列按字体实际宽度定宽，避免“召集人”这类三字键被裁掉最后一笔
        self.detail_key_w = tkfont.Font(font=(UI_FONT, 9)).measure("会议") + 14

        # 会议入口固定在信息区下方，任何长度的内容都挤不掉“加入会议”
        self.detail_action = tk.Frame(self.detail, bg=CARD)
        self.detail_action.grid(row=2, column=0, sticky="ew", padx=14, pady=(0, 2))

        foot = tk.Frame(self.detail, bg=CARD)
        foot.grid(row=3, column=0, sticky="ew", padx=14, pady=(0, 12))
        foot.columnconfigure(0, weight=1)
        self.btn_edit = ttk.Button(foot, text="编辑", width=5, command=self.edit_selected)
        self.btn_edit.grid(row=0, column=0, sticky="w")
        self.btn_done = ttk.Button(foot, text="完成", width=5, style="Ghost.TButton",
                                   command=self.toggle_done)
        self.btn_done.grid(row=0, column=1, sticky="e", padx=(0, 6))
        self.btn_del = ttk.Button(foot, text="删除", width=5, command=self.delete_selected)
        self.btn_del.grid(row=0, column=2, sticky="e")

        self._render_detail(None)

    # -- 视图数据 -----------------------------------------------------------
    def _quick_chip(self, mode: str) -> None:
        self.chip_mode = mode
        self.range_var.set(CHIP_LABELS.get(mode, CHIP_LABELS["all"]))
        self.refresh()

    def set_filter(self, key: str) -> None:
        self.filter_key = key
        self.refresh()

    def _query_events(self) -> List[Dict[str, Any]]:
        today0 = datetime.combine(date.today(), time(0, 0))
        kw = "" if self.search_var.get().strip() == "" else self.search_var.get().strip()
        project = None if self.project_var.get() == "全部" else self.project_var.get()
        tag = None if self.tag_var.get() == "全部" else self.tag_var.get()
        if self.filter_key == "today":
            evs = self.store.list_events(start=C.to_iso(today0),
                                         end=C.to_iso(today0 + timedelta(days=1)), keyword=kw,
                                         project=project, tag=tag)
        elif self.filter_key == "week":
            evs = self.store.list_events(start=C.to_iso(today0),
                                         end=C.to_iso(today0 + timedelta(days=7)), keyword=kw,
                                         project=project, tag=tag)
        elif self.filter_key == "task":
            evs = self.store.list_events(kind="task", status="pending", keyword=kw,
                                         project=project, tag=tag)
        elif self.filter_key == "done":
            evs = self.store.list_events(status="done", keyword=kw, project=project, tag=tag)
        else:
            evs = self.store.list_events(keyword=kw, project=project, tag=tag)
        if self.filter_key in ("today", "week", "all"):
            # 与导航计数同口径：已取消的条目不在"全部/今日/未来 7 天"里出现
            evs = [e for e in evs if e["status"] != "cancelled"]
        if self.chip_mode == "open":
            evs = [e for e in evs if e["status"] == "pending"]
        elif self.chip_mode == "alert":
            now = datetime.now()
            evs = [e for e in evs if e["status"] == "pending" and e["start"] and
                   C.from_iso(e["start"]) < now + timedelta(hours=24)]
        if not kw:
            evs = sorted(evs, key=lambda e: (e["status"] != "pending", e["start"] or "9999"))
        return evs

    def _refresh_filter_options(self) -> None:
        projects = ["全部"] + self.store.distinct_projects()
        tags = ["全部"] + self.store.distinct_tags()
        self.project_box.configure(values=projects)
        self.tag_box.configure(values=tags)
        if self.project_var.get() not in projects:
            self.project_var.set("全部")
        if self.tag_var.get() not in tags:
            self.tag_var.set("全部")

    def refresh(self) -> None:
        sel = self.selected_event()
        keep_id = sel["id"] if sel else None
        self.tree.delete(*self.tree.get_children())
        self.row_map.clear()

        evs = self._query_events()
        self._refresh_filter_options()
        today = date.today()
        now = datetime.now()
        for ev in evs:
            bucket = C.status_bucket(ev, now)
            st_txt = C.STATUS_LABEL.get(ev["status"], "")
            if ev["status"] == "pending" and bucket == "overdue":
                st_txt = "已逾期"
            kind = C.KIND_LABEL.get(ev["kind"], "")
            place = ev.get("location") or ""
            if len(place) > 22:
                place = place[:22] + "…"
            iid = self.tree.insert("", "end", values=(
                C.fmt_range(ev, today=today), ev["title"], kind, place, st_txt), tags=(bucket,))
            self.row_map[iid] = ev

        if evs:
            self.empty_lbl.place_forget()
        else:
            self.empty_lbl.place(relx=0.5, rely=0.45, anchor="center")

        titles = {"today": "今日", "week": "未来 7 天", "all": "全部日程",
                  "task": "待办任务", "done": "已完成"}
        self.list_title.configure(text=titles.get(self.filter_key, "日程"))

        counts = self.store.counts()
        nav_text = {"today": f"今日 {counts['today']}", "week": f"未来 7 天 {counts['week']}",
                    "all": f"全部 {counts['all']}", "task": f"待办 {counts['task']}",
                    "done": f"已完成 {counts['done']}"}
        for k, b in self.nav.items():
            selected = (k == self.filter_key)
            b.configure(text=nav_text[k],
                        bg=ACCENT if selected else CHIP_BG,
                        fg="#FFFFFF" if selected else SUB)
        if counts["overdue"]:
            self.alert_lbl.configure(text=f"逾期 {counts['overdue']} 项，请尽快处理")
        else:
            self.alert_lbl.configure(text="")

        # 摘要
        pend = [e for e in evs if e["status"] == "pending"]
        if pend:
            nxt = min(pend, key=lambda e: e["start"] or "9999")
            summary = f"共 {len(evs)} 条 · 待办 {len(pend)} · 最近一项 {C.fmt_range(nxt)}"
        else:
            summary = f"共 {len(evs)} 条"
        self.summary.configure(text=summary)

        if keep_id:
            for iid, ev in self.row_map.items():
                if ev["id"] == keep_id:
                    self.tree.selection_set(iid)
                    self.tree.see(iid)
                    break
            else:
                self._render_detail(None)
        else:
            self._render_detail(None)
        self._update_status()
        tw = self.timeline_win
        if tw is not None and tw.winfo_exists():
            tw.reload_data(keep_status=True)
        self.auto_publish()

    def selected_event(self) -> Optional[Dict[str, Any]]:
        sel = self.selected_events()
        return sel[0] if sel else None

    def selected_events(self) -> List[Dict[str, Any]]:
        return [self.row_map[iid] for iid in self.tree.selection() if iid in self.row_map]

    def _selected_ids(self) -> List[int]:
        return [int(ev["id"]) for ev in self.selected_events()]

    def _render_detail(self, ev: Optional[Dict[str, Any]]) -> None:
        for w in self.detail_body.winfo_children():
            w.destroy()
        for w in self.detail_action.winfo_children():
            w.destroy()
        self.detail_scroll.reset()
        if not ev:
            label(self.detail_body, "未选择条目", 10, False, SUB).pack(anchor="w", pady=(8, 6))
            label(self.detail_body, "在左侧列表点选一条日程，这里会显示时间、地点、参会人与提醒档位。",
                  9, False, SUB, justify="left", wraplength=214).pack(anchor="w")
            self.btn_edit.state(["disabled"])
            self.btn_done.state(["disabled"])
            self.btn_del.state(["disabled"])
            self.detail_scroll.bind_wheel()
            return

        self.btn_edit.state(["!disabled"])
        self.btn_done.state(["!disabled"])
        self.btn_del.state(["!disabled"])
        done = ev["status"] == "done"
        self.btn_done.configure(text="撤销完成" if done else "完成", width=7 if done else 5)

        avail = max(160, (self.detail_scroll.canvas.winfo_width() or 218) - 16)
        wrap_val = max(110, avail - self.detail_key_w)
        title = tk.Label(self.detail_body, text=ev["title"], font=(UI_FONT, 12, "bold"),
                         fg=TEXT, bg=CARD, anchor="w", justify="left", wraplength=avail)
        title.pack(anchor="w", pady=(2, 10))

        rows = [
            ("时间", C.fmt_range(ev)),
            ("结束", ev.get("end") or "—"),
            ("类型", C.KIND_LABEL.get(ev["kind"], "") + " · " + C.STATUS_LABEL.get(ev["status"], "")),
            ("地点", ev.get("location") or "—"),
            ("项目", ev.get("project") or "—"),
            ("标签", ev.get("tags") or "—"),
            ("召集人", ev.get("organizer") or "—"),
            ("参会人", ev.get("attendees") or "—"),
            ("提醒", C.remind_text(ev.get("remind", ""))),
            ("来源", {"ics": "日历邀请", "eml": "会议邮件", "text": "粘贴文本", "manual": "手工新建"}
             .get(ev.get("source"), ev.get("source") or "—")),
        ]
        if ev.get("kind") == C.KIND_TASK:
            blocks = self.store.list_blocks(task_id=int(ev["id"]))
            if blocks:
                parts = [C.fmt_range(b, with_date=False) for b in blocks[:2]]
                more = f" 等 {len(blocks)} 段" if len(blocks) > 2 else ""
                rows.append(("阻断", " · ".join(parts) + more))
        if ev.get("series_id"):
            info = self.store.series_info(ev["series_id"])
            rule = C.REPEAT_LABEL.get(ev.get("repeat") or info.get("rule") or "", "重复")
            txt = f"{rule} · 同系列 {info['total']} 场"
            if info.get("skip_nonwork"):
                cn = info.get("calendar_names") or []
                txt += (" · 跳过周末和节假日（" + "、".join(cn) + "）") if cn \
                    else " · 跳过周末（未选节假日）"
            if info.get("ended"):
                txt += " · 已结束"
            rows.append(("重复", txt))
        for k, v in rows:
            row = tk.Frame(self.detail_body, bg=CARD)
            row.pack(fill="x", pady=2)
            row.columnconfigure(0, minsize=self.detail_key_w)
            row.columnconfigure(1, weight=1)
            tk.Label(row, text=k, font=(UI_FONT, 9), fg=SUB, bg=CARD,
                     anchor="w").grid(row=0, column=0, sticky="w")
            tk.Label(row, text=str(v), font=(UI_FONT, 10), fg=TEXT, bg=CARD,
                     anchor="w", justify="left", wraplength=wrap_val).grid(
                row=0, column=1, sticky="w")

        series_open = False
        if ev.get("series_id"):
            info = self.store.series_info(ev["series_id"])
            if info.get("ended"):
                label(self.detail_body,
                      f"重复已结束（{(info.get('ended') or '')[:10]}）",
                      9, False, SUB).pack(anchor="w", pady=(6, 0))
            else:
                series_open = True

        target = C.join_target(ev)
        jm = C.join_modes(ev)
        if target:
            tk.Frame(self.detail_action, bg=LINE, height=1).pack(fill="x", pady=(0, 4))
            has_code = bool(target.get("code"))
            modes = available_modes(jm.get("modes") or [])
            primary = next((m for m in modes if m.get("primary")), None)
            btn_text = primary_join_text(ev, target, primary)
            if modes and primary:
                ttk.Button(self.detail_action, text=btn_text, style="Ghost.TButton",
                           command=lambda j=jm, m=primary: join(self, j, m)).pack(fill="x")
                others = [m for m in modes if m is not primary]
                if others:
                    row = tk.Frame(self.detail_action, bg=CARD)
                    row.pack(fill="x", pady=(3, 0))
                    for m in others:
                        short = _MODE_SHORT.get(m.get("key") or "", m.get("label") or "")
                        ttk.Button(row, text=short, style="Ghost.TButton",
                                   command=lambda j=jm, mm=m: join(self, j, mm)
                                   ).pack(side="left", expand=True, fill="x", padx=(0, 3))
            else:
                ttk.Button(self.detail_action, text=btn_text, style="Ghost.TButton",
                           command=lambda t=target: open_join(self, t)).pack(fill="x")
            shown = (f"{target.get('platform')} "
                     + C.code_text(target["code"], target.get("key") or "tencent")
                     + (f" · 密码 {target['pwd']}" if target.get("pwd") else "")
                     if has_code else short_url(target["url"]))
            lbl = tk.Label(self.detail_action, text=shown, font=(UI_FONT, 8), fg=SUB,
                           bg=CARD, anchor="w", justify="left", wraplength=214, cursor="hand2")
            lbl.pack(fill="x", pady=(2, 0))
            lbl.bind("<Button-1>", lambda e, t=target: open_join(self, t))
        if series_open:
            ttk.Button(self.detail_action, text="结束重复…", style="Ghost.TButton",
                       command=self.end_series_ui).pack(fill="x", pady=(6, 0))

        if ev.get("note"):
            tk.Frame(self.detail_body, bg=LINE, height=1).pack(fill="x", pady=(8, 6))
            label(self.detail_body, "备注", 9, True, SUB).pack(anchor="w")
            tk.Label(self.detail_body, text=ev["note"][:600], font=(UI_FONT, 9), fg=TEXT,
                     bg=CARD, anchor="w", justify="left", wraplength=avail).pack(anchor="w", pady=(2, 0))

        if C.status_bucket(ev) == "overdue":
            label(self.detail_body, "已过开始时间且未完成", 9, True, RED).pack(anchor="w", pady=(8, 0))
        self.detail_scroll.bind_wheel()

    def show_detail(self) -> None:
        ev = self.selected_event()
        if ev:
            self._render_detail(ev)

    # -- 操作 ---------------------------------------------------------------
    def new_meeting(self) -> None:
        EventDialog(self, kind=C.KIND_MEETING, on_saved=self._after_saved)

    def new_task(self) -> None:
        EventDialog(self, kind=C.KIND_TASK, on_saved=self._after_saved)

    def open_timeline(self) -> None:
        if self.timeline_win is not None and self.timeline_win.winfo_exists():
            self.timeline_win.deiconify()
            self.timeline_win.lift()
            self.timeline_win.focus_set()
            return
        self.timeline_win = TimelineWindow(self)

    def quick_add(self) -> None:
        QuickAddDialog(self, on_saved=self._after_saved)

    def _after_saved(self, eid: int) -> None:
        self.refresh()
        for iid, ev in self.row_map.items():
            if ev["id"] == eid:
                self.tree.selection_set(iid)
                self.tree.see(iid)
                self._render_detail(ev)
                break

    def edit_selected(self) -> None:
        ev = self.selected_event()
        if not ev:
            messagebox.showinfo(APP_TITLE, "请先选中一条日程。", parent=self)
            return
        EventDialog(self, kind=ev["kind"], event=ev, on_saved=self._after_saved)

    def end_series_ui(self) -> None:
        """从当前场次终止整个重复组（不是只删这一场）。"""
        ev = self.selected_event()
        if not ev:
            messagebox.showinfo(APP_TITLE, "请先选中重复组中的任意一场。", parent=self)
            return
        if not ev.get("series_id"):
            messagebox.showinfo(APP_TITLE, "这条日程不属于重复组。\n"
                                "重复组来自新建时选了“每日/每周/每两周/每月”，或导入的重复邀请。",
                                parent=self)
            return
        SeriesEndDialog(self, ev, on_done=self._after_series_end)

    def _after_series_end(self, message: str) -> None:
        self._render_detail(None)
        self.refresh()
        if hasattr(self, "status_left"):
            self.status_left.configure(text=message)

    def toggle_done(self) -> None:
        events = self.selected_events()
        if not events:
            return
        if len(events) > 1:
            self.batch_done()
            return
        ev = events[0]
        new_status = "pending" if ev["status"] == "done" else "done"
        self.store.set_status(ev["id"], new_status)
        self.refresh()

    def batch_done(self) -> None:
        ids = self._selected_ids()
        if not ids:
            messagebox.showinfo(APP_TITLE, "请先勾选要批量完成的日程。", parent=self)
            return
        self.store.set_status_many(ids, "done")
        self.refresh()

    def batch_cancel(self) -> None:
        ids = self._selected_ids()
        if not ids:
            messagebox.showinfo(APP_TITLE, "请先勾选要批量取消的日程。", parent=self)
            return
        if not messagebox.askyesno(APP_TITLE, f"确定取消选中的 {len(ids)} 条日程？", parent=self):
            return
        self.store.set_status_many(ids, "cancelled")
        self.refresh()

    def batch_delete(self) -> None:
        ids = self._selected_ids()
        if not ids:
            messagebox.showinfo(APP_TITLE, "请先勾选要批量删除的日程。", parent=self)
            return
        if not messagebox.askyesno(APP_TITLE, f"确定删除选中的 {len(ids)} 条日程？此操作不可撤销。",
                                   parent=self):
            return
        self.store.delete_events_many(ids)
        self._render_detail(None)
        self.refresh()

    def delete_selected(self) -> None:
        events = self.selected_events()
        if not events:
            return
        if len(events) > 1:
            self.batch_delete()
            return
        ev = events[0]
        if not messagebox.askyesno(APP_TITLE, f"删除“{ev['title']}”？此操作不可撤销。", parent=self):
            return
        self.store.delete_event(ev["id"])
        self._render_detail(None)
        self.refresh()

    def _on_right_click(self, event) -> None:
        iid = self.tree.identify_row(event.y)
        if iid:
            self.tree.selection_set(iid)
            self.show_detail()
            self.menu.tk_popup(event.x_root, event.y_root)

    def import_files(self) -> None:
        paths = filedialog.askopenfilenames(
            parent=self, title="选择会议通知",
            filetypes=[("日历与邮件", "*.ics *.eml *.txt *.md"), ("所有文件", "*.*")])
        if not paths:
            return
        cands: List[Dict[str, Any]] = []
        errors: List[str] = []
        for p in paths:
            try:
                cands.extend(C.parse_file(p))
            except Exception as exc:
                errors.append(f"{os.path.basename(p)}：{exc}")
        if errors:
            messagebox.showwarning(APP_TITLE, "以下文件未能解析：\n" + "\n".join(errors), parent=self)
        self._open_import_preview(cands, source_desc=f"已选 {len(paths)} 个文件")

    def paste_notice(self) -> None:
        PasteDialog(self, on_parsed=self._open_import_preview)

    def _open_import_preview(self, cands: List[Dict[str, Any]], source_desc: str = "") -> None:
        if not cands:
            messagebox.showinfo(APP_TITLE, "没有识别到会议要素。\n可以换一段文字，或直接手工新建。",
                                parent=self)
            return
        if len(cands) > MAX_IMPORT_CANDIDATES:
            if not messagebox.askyesno(
                    APP_TITLE,
                    f"识别到 {len(cands)} 条，超过预览上限 {MAX_IMPORT_CANDIDATES} 条。\n"
                    f"只预览前 {MAX_IMPORT_CANDIDATES} 条，其余请拆分文件后再导入。继续？",
                    parent=self):
                return
            cands = cands[:MAX_IMPORT_CANDIDATES]
            source_desc = (source_desc + f"（已截取前 {MAX_IMPORT_CANDIDATES} 条）").strip()
        ImportDialog(self, cands, source_desc=source_desc, on_imported=self._after_import)

    def _after_import(self, ids: List[int]) -> None:
        self.refresh()
        if ids:
            for iid, ev in self.row_map.items():
                if ev["id"] == ids[0]:
                    self.tree.selection_set(iid)
                    self.tree.see(iid)
                    self._render_detail(ev)
                    break

    def auto_publish(self) -> Optional[Dict[str, Any]]:
        """内容有变化时重写订阅文件；未启用或内容未变则跳过。"""
        now = datetime.now()
        if (now - self._publish_checked).total_seconds() < 5:
            return None
        self._publish_checked = now
        cfg = C.publish_config(self.store)
        if not cfg["enabled"]:
            return None
        try:
            sig = C.publish_signature(self.store, past_days=cfg["past_days"],
                                      future_days=cfg["future_days"])
        except Exception:
            logging.exception("publish signature failed")
            return None
        if sig == self._publish_sig:
            return None
        return self.publish_now(quiet=True)

    def publish_now(self, quiet: bool = False) -> Optional[Dict[str, Any]]:
        try:
            info = C.publish_feed(self.store)
        except Exception as exc:
            logging.exception("publish feed failed")
            try:
                self.store.set_setting("publish_last_error", str(exc))
            except Exception:
                pass
            if not quiet:
                messagebox.showerror(APP_TITLE, f"发布失败：{exc}", parent=self)
            return None
        cfg = C.publish_config(self.store)
        try:
            self._publish_sig = C.publish_signature(
                self.store, past_days=cfg["past_days"], future_days=cfg["future_days"])
        except Exception:
            self._publish_sig = None
        if hasattr(self, "status_left"):
            self.status_left.configure(
                text=f"已发布 {info['count']} 条到 {os.path.basename(info['path'])}")
        return info

    def export_dialog(self, fmt: str = "ics") -> None:
        evs = list(self.row_map.values())
        if not evs:
            messagebox.showinfo(APP_TITLE, "当前视图没有可导出的条目。", parent=self)
            return
        if fmt == "csv":
            ext, label, types = ".csv", "CSV 清单", [("CSV 清单", "*.csv")]
        else:
            ext, label, types = ".ics", "日历文件", [("日历文件", "*.ics")]
        path = filedialog.asksaveasfilename(
            parent=self, title=f"导出为{label}",
            defaultextension=ext,
            initialfile=f"日程_{date.today():%Y%m%d}{ext}",
            filetypes=types)
        if not path:
            return
        # 按菜单选择的格式落盘，不靠文件名猜：CSV 内容不会存成 .ics
        if not path.lower().endswith(ext):
            path += ext
        try:
            if fmt == "csv":
                C.export_csv(evs, path)
            else:
                C.export_ics(evs, path)
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"导出失败：{exc}", parent=self)
            return
        messagebox.showinfo(APP_TITLE, f"已导出 {len(evs)} 条到：\n{path}", parent=self)

    def open_settings(self) -> None:
        SettingsDialog(self)

    # -- 提醒 ---------------------------------------------------------------
    def _start_scheduler(self) -> None:
        t = threading.Thread(target=self._scheduler_loop, daemon=True)
        t.start()

    def _scheduler_loop(self) -> None:
        while not self.stop_event.is_set():
            try:
                for due in self.store.due_reminders():
                    self.queue.put(due)
                missed = self.store.missed_reminders()
                if missed:
                    self.queue.put({"kind": "missed", "items": missed})
            except Exception:
                logging.exception("scheduler loop failed")
            self.stop_event.wait(20)

    def _poll_queue(self) -> None:
        try:
            while True:
                due = self.queue.get_nowait()
                try:
                    if due.get("kind") == "tray":
                        self._handle_tray_action(due.get("action", ""))
                    elif due.get("kind") == "missed":
                        self._show_missed(due.get("items") or [])
                    else:
                        self._show_reminder(due)
                except Exception:
                    logging.exception("handle queued item failed")
        except queue.Empty:
            pass
        finally:
            if not self.stop_event.is_set():
                self.after(700, self._poll_queue)

    def _show_reminder(self, due: Dict[str, Any]) -> None:
        eid = due["event_id"]
        existing = self.popups.get(eid)
        try:
            alive = bool(existing is not None and existing.winfo_exists())
        except tk.TclError:
            alive = False
        if alive:
            # 同一事件已有弹窗：把这条提醒记成已处理，避免稍后被误报成“错过”
            try:
                self.store.mark_reminder(due["rid"], 2)
            except Exception:
                logging.exception("mark covered reminder failed")
            return
        # 同名日程在同一分钟撞车（每日例会“今天到点”与“明天提前1天”常常同时到期），
        # 合并进已弹出的那个窗口，不再另开一个标题相同的窗
        twin = self._twin_popup(due)
        if twin is not None:
            try:
                self.store.mark_reminder(due["rid"], 2)
            except Exception:
                logging.exception("mark merged reminder failed")
            twin.add_merged(due)
            return
        self.popups.pop(eid, None)
        self.store.mark_reminder(due["rid"], 1)
        popup = ReminderPopup(self, due)
        self.popups[eid] = popup
        if self.store.get_setting("sound", "1") == "1":
            self._play_sound()

    def _twin_popup(self, due: Dict[str, Any]) -> Optional["ReminderPopup"]:
        """找一个标题相同、到期时刻相差 60 秒以内的活弹窗，用于合并。"""
        def ts(item: Dict[str, Any]) -> Optional[datetime]:
            raw = str(item.get("fire_at") or "").strip().replace("T", " ")[:19]
            for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
                try:
                    return datetime.strptime(raw, fmt)
                except (ValueError, TypeError):
                    continue
            return None

        when = ts(due)
        if when is None:
            return None
        title = (due.get("title") or "").strip()
        for p in list(self.popups.values()):
            try:
                if not p.winfo_exists():
                    continue
            except tk.TclError:
                continue
            if (p.due.get("title") or "").strip() != title:
                continue
            other = ts(p.due)
            if other is not None and abs((when - other).total_seconds()) <= 60:
                return p
        return None

    def _show_missed(self, items: List[Dict[str, Any]]) -> None:
        """休眠/关机期间错过的提醒，汇总一条提示，不静默丢弃。"""
        if not items:
            return
        if self.missed_popup is not None and self.missed_popup.winfo_exists():
            self.missed_popup.destroy()
        self.missed_popup = MissedPopup(self, items)

    def _play_sound(self, path: Optional[str] = None) -> None:
        def run():
            try:
                import winsound
                custom = path if path is not None else self.store.get_setting(
                    "sound_file", "")
                wav = Path(custom).expanduser() if custom.strip() else sound_path()
                if not wav.is_file():
                    wav = sound_path()
                if not wav.is_file():
                    for _ in range(2):
                        winsound.MessageBeep(winsound.MB_ICONEXCLAMATION)
                elif wav.suffix.lower() == ".wav":
                    winsound.PlaySound(
                        str(wav), winsound.SND_FILENAME | winsound.SND_ASYNC)
                else:
                    self._mci_play(wav)
            except Exception:
                try:
                    import winsound
                    winsound.MessageBeep(winsound.MB_ICONEXCLAMATION)
                except Exception:
                    pass
        threading.Thread(target=run, daemon=True).start()

    @staticmethod
    def _mci_play(path: Path) -> None:
        """mp3 等非 WAV 用 MCI 播放；MCI 只认 8.3 短路径时先转短路径。"""
        mci = ctypes.windll.winmm.mciSendStringW
        buf = ctypes.create_unicode_buffer(260)
        target = str(path)
        if ctypes.windll.kernel32.GetShortPathNameW(target, buf, 260):
            target = buf.value
        alias = "sa_snd_%d" % threading.get_ident()
        mci(f"close {alias}", None, 0, None)
        if mci(f'open "{target}" type mpegvideo alias {alias}', None, 0, None) != 0:
            raise OSError("MCI 无法打开音频")
        try:
            if mci(f"play {alias} wait", None, 0, None) != 0:
                raise OSError("MCI 播放失败")
        finally:
            mci(f"close {alias}", None, 0, None)

    def _tick_status(self) -> None:
        self._update_status()
        self.auto_publish()
        self.after(30000, self._tick_status)

    def _update_status(self) -> None:
        nxt = self.store.upcoming_next()
        if nxt:
            self.status_left.configure(
                text=f"下一条提醒：{nxt['fire_at']} · {nxt['title']}（{_offset_text(nxt['offset'])}）")
        else:
            self.status_left.configure(text="暂无待触发的提醒")
        short = os.path.join(os.path.basename(os.path.dirname(self.store.path)),
                             os.path.basename(self.store.path))
        self.status_right.configure(text=f"数据：{short}")

    def _save_geometry(self) -> None:
        try:
            self.store.set_setting("geometry", self.geometry())
        except Exception:
            pass

    def on_close(self) -> None:
        """主窗口关闭：托盘可用时隐藏到托盘；否则按原流程退出。"""
        self._save_geometry()
        if self._tray_ready and self.tray is not None:
            self.withdraw()
            return
        self._quit_app()

    def _show_from_tray(self) -> None:
        self.deiconify()
        self.lift()
        self.focus_force()

    def _handle_tray_action(self, action: str) -> None:
        if action == "show":
            self._show_from_tray()
        elif action == "quit":
            self._quit_app()

    def _quit_app(self) -> None:
        self._save_geometry()
        self.stop_event.set()
        try:
            if self.tray is not None:
                self.tray.stop()
        except Exception:
            logging.exception("tray stop failed")
        self.destroy()


def _offset_text(offset: int) -> str:
    if offset < 0:
        return f"稍后 {abs(offset)} 分钟"
    if offset == 0:
        return "到点"
    if offset % 1440 == 0 and offset >= 1440:
        return f"提前 {offset // 1440} 天"
    if offset % 60 == 0 and offset >= 60:
        return f"提前 {offset // 60} 小时"
    return f"提前 {offset} 分钟"


# ---------------------------------------------------------------------------
# 时间轴窗口
# ---------------------------------------------------------------------------

WEEKDAY_CN = ("周一", "周二", "周三", "周四", "周五", "周六", "周日")


class TimelineWindow(tk.Toplevel):
    """日 / 周时间轴：把待办任务拖进时间格，生成不会改任务的阻断。"""

    def __init__(self, app: "App"):
        super().__init__(app)
        self.app = app
        self.store = app.store
        self.mode = "day"
        self.anchor = date.today()
        self.blocks: List[Dict[str, Any]] = []
        self.events: List[Dict[str, Any]] = []
        self.tasks: List[Dict[str, Any]] = []
        self.task_map: Dict[str, Dict[str, Any]] = {}
        self.task_rows: List[Dict[str, Any]] = []
        self._drag_task: Optional[Dict[str, Any]] = None
        self._task_press_xy = (0, 0)
        self._task_ghost: Optional[tk.Toplevel] = None
        self._drag_block: Optional[Dict[str, Any]] = None
        self._block_press = (0, 0)
        self._block_candidate: Optional[Dict[str, Any]] = None
        self._selected_block_id: Optional[int] = None
        self._menu_block_id: Optional[int] = None

        self.title("时间轴 · " + APP_TITLE)
        self.configure(bg=BG)
        self.minsize(900, 560)
        self.transient(app)
        self._build()
        fit_dialog(self, app, pref_w=1200, pref_h=760, min_w=900, min_h=560)
        self.bind("<Escape>", lambda e: self._close())
        self.after(20, self.reload_data)
        self.protocol("WM_DELETE_WINDOW", self._close)

    def _build(self) -> None:
        header = tk.Frame(self, bg=HEADER_BG, height=66)
        header.pack(fill="x")
        header.pack_propagate(False)

        brand = tk.Frame(header, bg=HEADER_BG)
        brand.pack(side="left", padx=(18, 12), pady=10)
        label(brand, "时间轴", 15, True, ACCENT_TEXT, HEADER_BG).pack(anchor="w")
        label(brand, "拖任务进时间格，只占时间不改截止", 9, False, SUB, HEADER_BG).pack(anchor="w")

        modes = tk.Frame(header, bg=HEADER_BG)
        modes.pack(side="left", padx=(4, 10))
        self.mode_btns: Dict[str, tk.Button] = {}
        for key, text in (("day", "日"), ("week", "周")):
            b = tk.Button(modes, text=text, font=(UI_FONT, 10, "bold"), bd=0, relief="flat",
                          bg=CHIP_BG, fg=SUB, activebackground=ACCENT_SOFT,
                          activeforeground=ACCENT_TEXT, padx=14, pady=5, cursor="hand2",
                          command=lambda k=key: self.set_mode(k))
            b.pack(side="left", padx=(0, 4))
            self.mode_btns[key] = b

        nav = tk.Frame(header, bg=HEADER_BG)
        nav.pack(side="left", padx=(4, 0))
        ttk.Button(nav, text="‹", width=3, style="Header.TButton",
                   command=lambda: self.shift(-1)).pack(side="left")
        ttk.Button(nav, text="今天", style="Header.TButton",
                   command=self.go_today).pack(side="left", padx=4)
        ttk.Button(nav, text="›", width=3, style="Header.TButton",
                   command=lambda: self.shift(1)).pack(side="left")

        self.date_lbl = label(header, "", 11, True, TEXT, HEADER_BG)
        self.date_lbl.pack(side="left", padx=(14, 0))

        footer = tk.Frame(self, bg=BG)
        footer.pack(side="bottom", fill="x", padx=18, pady=(6, 10))
        self.status_lbl = label(footer, "", 9, False, SUB, BG)
        self.status_lbl.pack(side="left")
        label(footer, "拖绿色块改时间 · 右键改时长/移除 · 双击打开",
              9, False, SUB, BG).pack(side="right")

        body = tk.Frame(self, bg=BG)
        body.pack(fill="both", expand=True, padx=14, pady=(8, 0))
        body.columnconfigure(1, weight=1)
        body.rowconfigure(0, weight=1)

        # 左侧待办任务
        left = card(body, width=258)
        left.grid(row=0, column=0, sticky="ns", padx=(0, 8))
        left.pack_propagate(False)
        lhead = tk.Frame(left, bg=CARD)
        lhead.pack(fill="x", padx=12, pady=(10, 4))
        label(lhead, "待办任务", 10, True, TEXT).pack(side="left")
        self.task_count_lbl = label(lhead, "", 9, False, SUB)
        self.task_count_lbl.pack(side="right")
        label(left, "拖到右侧时间格 → 生成阻断", 8, False, SUB).pack(anchor="w", padx=12)
        list_wrap = tk.Frame(left, bg=CARD)
        list_wrap.pack(fill="both", expand=True, padx=(6, 4), pady=(4, 8))
        list_wrap.columnconfigure(0, weight=1)
        list_wrap.rowconfigure(0, weight=1)
        self.task_list = tk.Listbox(list_wrap, font=(UI_FONT, 9), bd=0, highlightthickness=0,
                                    activestyle="none", exportselection=False,
                                    selectbackground=ACCENT_SOFT, selectforeground=ACCENT_TEXT)
        self.task_list.grid(row=0, column=0, sticky="nsew")
        tsb = ttk.Scrollbar(list_wrap, orient="vertical", command=self.task_list.yview)
        tsb.grid(row=0, column=1, sticky="ns")
        self.task_list.configure(yscrollcommand=tsb.set)
        self.task_list.bind("<ButtonPress-1>", self._task_press)
        self.task_list.bind("<B1-Motion>", self._task_motion)
        self.task_list.bind("<ButtonRelease-1>", self._task_release)
        self.task_list.bind("<Double-1>", self._task_double)
        self.task_list.bind("<MouseWheel>",
                            lambda e: (self.task_list.yview_scroll(int(-e.delta / 120), "units"), "break")[1])

        # 右侧时间轴
        right = card(body)
        right.grid(row=0, column=1, sticky="nsew")
        right.columnconfigure(0, weight=1)
        right.rowconfigure(2, weight=1)
        self.tl_head = tk.Frame(right, bg=CARD, height=40)
        self.tl_head.grid(row=0, column=0, columnspan=2, sticky="ew", padx=(1, 0), pady=(4, 0))
        self.tl_head.grid_propagate(False)
        self.tl_head.columnconfigure(0, minsize=TL_GUTTER)
        # 全天日程条：画布只覆盖 06:00-24:00，全天条目单独放在上方一行
        self.allday_bar = tk.Frame(right, bg=CARD)
        self.allday_bar.grid(row=1, column=0, columnspan=2, sticky="ew", padx=(1, 0))
        self.allday_bar.bind("<Configure>", self._on_allday_resize)
        self.tl_canvas = tk.Canvas(right, bg=CARD, highlightthickness=0, bd=0)
        self.tl_canvas.grid(row=2, column=0, sticky="nsew", padx=(1, 0), pady=(0, 1))
        self.tl_vbar = ttk.Scrollbar(right, orient="vertical", command=self.tl_canvas.yview)
        self.tl_vbar.grid(row=2, column=1, sticky="ns")
        self.tl_canvas.configure(yscrollcommand=self.tl_vbar.set)
        self.tl_canvas.bind("<Configure>", lambda e: self._redraw())
        self.tl_canvas.bind("<ButtonPress-1>", self._canvas_press)
        self.tl_canvas.bind("<B1-Motion>", self._canvas_motion)
        self.tl_canvas.bind("<ButtonRelease-1>", self._canvas_release)
        self.tl_canvas.bind("<Double-1>", self._canvas_double)
        self.tl_canvas.bind("<Button-3>", self._canvas_right)
        self.tl_canvas.bind("<MouseWheel>", self._on_wheel)
        # 任务列表已单独绑定滚轮；不再在 Toplevel 层绑定，避免列表区滚动带动时间网格

        self.block_menu = tk.Menu(self, tearoff=0, font=(UI_FONT, 9))
        self.block_menu.add_command(label="打开任务", command=self._open_block_task)
        self.block_menu.add_separator()
        for minutes in C.BLOCK_DURATIONS:
            txt = f"{minutes} 分钟" if minutes < 60 else f"{minutes // 60} 小时"
            self.block_menu.add_command(label=txt,
                                        command=lambda m=minutes: self._set_block_duration(m))
        self.block_menu.add_separator()
        self.block_menu.add_command(label="移除阻断", command=self._delete_block)

        self._sync_mode()

    # -- 日期与数据 ---------------------------------------------------------
    def _days(self) -> List[date]:
        if self.mode == "week":
            first = C.start_of_week(self.anchor)
            return [first + timedelta(days=i) for i in range(7)]
        return [self.anchor]

    def _sync_mode(self) -> None:
        for key, b in self.mode_btns.items():
            active = (key == self.mode)
            b.configure(bg=ACCENT if active else CHIP_BG,
                        fg="#FFFFFF" if active else SUB)
        self._update_date()

    def _update_date(self) -> None:
        if self.mode == "week":
            first = C.start_of_week(self.anchor)
            last = first + timedelta(days=6)
            self.date_lbl.configure(text=f"{first:%Y-%m-%d} — {last:%m-%d}")
        else:
            self.date_lbl.configure(text=f"{self.anchor:%Y年%m月%d日} "
                                         f"{WEEKDAY_CN[self.anchor.weekday()]}")

    def set_mode(self, mode: str) -> None:
        if mode not in ("day", "week"):
            return
        if mode == "week":
            self.anchor = C.start_of_week(self.anchor)
        self.mode = mode
        self._sync_mode()
        self.reload_data()

    def shift(self, n: int) -> None:
        step = 7 if self.mode == "week" else 1
        self.anchor = self.anchor + timedelta(days=n * step)
        if self.mode == "week":
            self.anchor = C.start_of_week(self.anchor)
        self._update_date()
        self.reload_data()

    def go_today(self) -> None:
        self.anchor = date.today()
        if self.mode == "week":
            self.anchor = C.start_of_week(self.anchor)
        self._update_date()
        self.reload_data()

    def reload_data(self, keep_status: bool = False) -> None:
        days = self._days()
        r0 = datetime.combine(days[0], time(0, 0))
        r1 = datetime.combine(days[-1] + timedelta(days=1), time(0, 0))
        self.blocks = self.store.list_blocks(start=C.to_iso(r0), end=C.to_iso(r1))
        evs = self.store.list_events(start=C.to_iso(r0),
                                     end=C.to_iso(r1 - timedelta(minutes=1)))
        self.events = [e for e in evs if e.get("status") != C.STATUS_CANCELLED]
        self.tasks = self.store.list_events(kind=C.KIND_TASK, status=C.STATUS_PENDING)
        self._fill_tasks()
        self._fill_allday()
        self._update_date()
        self._redraw()
        if not keep_status:
            self._set_status("拖动左侧任务到时间格即可生成阻断；绿色块可拖动改时间。")

    def _fill_tasks(self) -> None:
        self.task_list.delete(0, "end")
        self.task_map.clear()
        self.task_rows.clear()
        counts = self.store.block_counts()
        self.tasks = sorted(self.tasks, key=lambda e: (e.get("start") or "9999", e["title"]))
        for i, ev in enumerate(self.tasks):
            due = ""
            if ev.get("start"):
                dt = C.from_iso(ev["start"])
                due = (f"{dt:%H:%M}" if dt and dt.date() == date.today()
                       else f"{dt:%m-%d %H:%M}" if dt else "")
            n = counts.get(int(ev["id"]), 0)
            title = ev["title"] if len(ev["title"]) <= 11 else ev["title"][:10] + "…"
            line = f"{title}   {due or '未定'}" + (f"  · 排{n}" if n else "")
            self.task_list.insert("end", line)
            self.task_rows.append(ev)
            self.task_map[str(i)] = ev
        self.task_count_lbl.configure(text=f"{len(self.tasks)} 项")

    def _fill_allday(self) -> None:
        """全天日程不落在 06:00-24:00 网格里，单独在画布上方排一行，条目多时自动换行。"""
        for w in self.allday_bar.winfo_children():
            w.destroy()
        chips = []
        for d in self._days():
            for ev in self.events:
                if not ev.get("all_day") or ev.get("status") == C.STATUS_CANCELLED:
                    continue
                st = C.from_iso(ev.get("start"))
                if not st:
                    continue
                en = C.from_iso(ev.get("end"))
                if en and en.time() != time(0, 0):
                    last = en.date()
                elif en:
                    last = (en.date() - timedelta(days=1))
                else:
                    last = st.date()
                if not (st.date() <= d <= last):
                    continue
                title = ev["title"]
                if len(title) > 12:
                    title = title[:11] + "…"
                chips.append((d, ev, title))
        if not chips:
            self.allday_bar.grid_remove()
            return
        self.allday_bar.grid()
        self._allday_w = self.allday_bar.winfo_width()
        avail = self._allday_w
        if avail < 80:
            avail = max(self.winfo_width() - TL_GUTTER - 24, 320)
        fnt = tkfont.Font(font=(UI_FONT, 8))
        row = None
        used = 0
        for d, ev, title in chips:
            text = f"{d:%m-%d} 全天 · {title}"
            need = fnt.measure(text) + 22
            if row is None or used + need > avail:
                row = tk.Frame(self.allday_bar, bg=CARD)
                row.pack(fill="x", anchor="w")
                used = 0
            b = tk.Button(row, text=text, font=(UI_FONT, 8), bd=0, relief="flat",
                          bg=AQUA_SOFT, fg=AQUA_DARK, activebackground="#C8F6FA",
                          activeforeground=AQUA_DARK, padx=8, pady=2, cursor="hand2",
                          command=lambda e=ev: self._edit_event(e))
            b.pack(side="left", padx=(0, 6), pady=2)
            used += need

    def _on_allday_resize(self, e) -> None:
        # 窗口拉宽/收窄后重排全天条，避免条目被裁掉
        if abs(e.width - getattr(self, "_allday_w", 0)) > 40:
            self._fill_allday()

    # -- 绘制 ---------------------------------------------------------------
    def _minutes(self, dt: datetime) -> float:
        return dt.hour * 60 + dt.minute + dt.second / 60

    def _y(self, dt: datetime) -> float:
        return TL_TOP_PAD + (self._minutes(dt) - C.DAY_START_HOUR * 60) * TL_PX_PER_MIN

    def _draw_head(self) -> None:
        for w in self.tl_head.winfo_children():
            w.destroy()
        days = self._days()
        for i, d in enumerate(days):
            self.tl_head.columnconfigure(i + 1, weight=1, uniform="tl")
        today = date.today()
        for i, d in enumerate(days):
            if self.mode == "week":
                text = f"{WEEKDAY_CN[d.weekday()]}\n{d:%m-%d}"
            else:
                text = f"{WEEKDAY_CN[d.weekday()]}  {d:%m-%d}"
            if d == today:
                fg, bg = ACCENT_TEXT, TODAY_BG
            else:
                fg, bg = SUB, CARD
            tk.Label(self.tl_head, text=text, font=(UI_FONT, 9, "bold" if d == today else "normal"),
                     fg=fg, bg=bg, justify="center", anchor="center").grid(
                row=0, column=i + 1, sticky="nsew", padx=(0, 1))

    def _layout_cards(self, d: date) -> Dict[tuple, tuple]:
        """同一天内重叠的会议/阻断分到并排车道，避免互相盖住。"""
        items = []
        for ev in self.events:
            if ev.get("kind") == C.KIND_TASK or ev.get("all_day") or \
                    ev.get("status") == C.STATUS_CANCELLED:
                continue
            st = C.from_iso(ev.get("start"))
            if not st:
                continue
            en = C.from_iso(ev.get("end")) or (st + timedelta(minutes=C.BLOCK_DEFAULT_MIN))
            day0 = datetime.combine(d, time(0, 0))
            view0 = day0 + timedelta(hours=C.DAY_START_HOUR)
            view1 = day0 + timedelta(days=1)
            if en <= view0 or st >= view1:
                continue
            items.append({"key": ("e", int(ev["id"])),
                          "start": max(st, view0), "end": min(en, view1)})
        for b in self.blocks:
            st = C.from_iso(b["start"])
            en = C.from_iso(b["end"])
            if not st or not en or st.date() != d:
                continue
            items.append({"key": ("b", int(b["id"])), "start": st, "end": en})
        out: Dict[tuple, tuple] = {}
        if not items:
            return out
        items.sort(key=lambda x: (x["start"], x["end"]))
        comp = []
        comp_end = None

        def flush(group):
            lane_ends: List[datetime] = []
            lane_of: Dict[tuple, int] = {}
            for row in group:
                idx = 0
                while idx < len(lane_ends) and lane_ends[idx] > row["start"]:
                    idx += 1
                if idx == len(lane_ends):
                    lane_ends.append(row["end"])
                else:
                    lane_ends[idx] = row["end"]
                lane_of[row["key"]] = idx
            total = len(lane_ends)
            for key, lane in lane_of.items():
                out[key] = (lane, total)

        for row in items:
            if comp and comp_end is not None and row["start"] >= comp_end:
                flush(comp)
                comp, comp_end = [], None
            comp.append(row)
            comp_end = row["end"] if comp_end is None else max(comp_end, row["end"])
        if comp:
            flush(comp)
        return out

    def _redraw(self) -> None:
        c = self.tl_canvas
        c.delete("all")
        self._draw_head()
        w = c.winfo_width()
        if w <= 1:
            return
        days = self._days()
        col_w = max(40.0, (w - TL_GUTTER) / len(days))
        content_h = int((C.DAY_END_HOUR - C.DAY_START_HOUR) * TL_HOUR_H) + TL_TOP_PAD + 6
        c.configure(scrollregion=(0, 0, w, content_h))

        for i, d in enumerate(days):
            x0 = TL_GUTTER + i * col_w
            if d.weekday() >= 5:
                c.create_rectangle(x0, 0, x0 + col_w, content_h, fill="#F2FAFF", outline="")
        for hour in range(C.DAY_START_HOUR, C.DAY_END_HOUR + 1):
            y = TL_TOP_PAD + (hour - C.DAY_START_HOUR) * TL_HOUR_H
            c.create_line(TL_GUTTER, y, w, y, fill=LINE)
            c.create_text(TL_GUTTER - 7, y, text=f"{hour:02d}:00", anchor="e",
                          font=(UI_FONT, 8), fill=SUB)
        for i in range(len(days) + 1):
            x = TL_GUTTER + i * col_w
            c.create_line(x, 0, x, content_h, fill=LINE)

        now = datetime.now()
        if now.date() in days:
            idx = days.index(now.date())
            x0 = TL_GUTTER + idx * col_w
            y = self._y(now)
            if 0 <= y <= content_h:
                c.create_line(x0 + 2, y, x0 + col_w - 2, y, fill=CORAL, width=2)

        for i, d in enumerate(days):
            x0 = TL_GUTTER + i * col_w
            layout = self._layout_cards(d)
            for ev in self.events:
                if ev.get("kind") == C.KIND_TASK:
                    continue
                lane, total = layout.get(("e", int(ev["id"])), (0, 1))
                cw = (col_w - 6) / max(1, total)
                self._draw_event(c, ev, d, x0 + 3 + lane * cw, max(30, cw - 2))
            for b in self.blocks:
                lane, total = layout.get(("b", int(b["id"])), (0, 1))
                cw = (col_w - 6) / max(1, total)
                self._draw_block(c, b, d, x0 + 3 + lane * cw, max(30, cw - 2))
            for ev in self.events:
                if ev.get("kind") == C.KIND_TASK:
                    self._draw_task_marker(c, ev, d, x0, col_w)

        if not self.blocks and not any(self._event_in_day(e, d) for d in days for e in self.events):
            c.create_text(TL_GUTTER + (w - TL_GUTTER) / 2, 80,
                          text="这一页还没有安排\n从左侧拖一个待办任务上来",
                          font=(UI_FONT, 10), fill=DONE_FG, justify="center")

    def _event_in_day(self, ev: Dict[str, Any], d: date) -> bool:
        st = C.from_iso(ev.get("start"))
        if not st or ev.get("status") == C.STATUS_CANCELLED:
            return False
        en = C.from_iso(ev.get("end")) or (st + timedelta(minutes=C.BLOCK_DEFAULT_MIN))
        day0 = datetime.combine(d, time(0, 0))
        view0 = day0 + timedelta(hours=C.DAY_START_HOUR)
        view1 = day0 + timedelta(days=1)
        return st < view1 and en > view0

    def _draw_task_marker(self, c: tk.Canvas, ev: Dict[str, Any], d: date,
                          x0: float, col_w: float) -> None:
        st = C.from_iso(ev.get("start"))
        if not st or st.date() != d or ev.get("all_day") or \
                ev.get("status") == C.STATUS_CANCELLED:
            return
        y = self._y(st)
        if not (0 <= y <= (C.DAY_END_HOUR - C.DAY_START_HOUR) * TL_HOUR_H + TL_TOP_PAD):
            return
        mark = c.create_rectangle(x0 + 3, y - 8, x0 + col_w - 4, y + 11,
                                  fill=SOON_BG, outline="#E8B84A", width=0)
        txt = c.create_text(x0 + 6, y, text="截止 " + self._clip(ev["title"], col_w),
                            anchor="w", font=(UI_FONT, 8), fill=SOON_FG)
        c.addtag_withtag("event", mark)
        c.addtag_withtag("event", txt)
        c.addtag_withtag(f"event:{ev['id']}", mark)
        c.addtag_withtag(f"event:{ev['id']}", txt)

    def _draw_event(self, c: tk.Canvas, ev: Dict[str, Any], d: date,
                    x0: float, col_w: float) -> None:
        st = C.from_iso(ev.get("start"))
        if not st:
            return
        day0 = datetime.combine(d, time(0, 0))
        view0 = day0 + timedelta(hours=C.DAY_START_HOUR)
        view1 = day0 + timedelta(days=1)
        if ev.get("all_day") or ev.get("status") == C.STATUS_CANCELLED:
            return
        en = C.from_iso(ev.get("end")) or (st + timedelta(minutes=C.BLOCK_DEFAULT_MIN))
        if en <= view0 or st >= view1:
            return
        orig_st, orig_en = st, en
        st = max(st, view0)
        en = min(en, view1)
        if en <= st:
            return
        y0, y1 = self._y(st), self._y(en)
        h = max(18.0, y1 - y0)
        done = ev.get("status") == C.STATUS_DONE
        fill, outline, fg = (("#EFF5F9", "#C2D2DE", DONE_FG) if done
                             else ("#DFF2FF", "#7FB9EE", ACCENT_TEXT))
        rect = c.create_rectangle(x0 + 3, y0 + 1, x0 + col_w - 4, y0 + h, fill=fill,
                                  outline=outline, width=1)
        c.addtag_withtag("event", rect)
        c.addtag_withtag(f"event:{ev['id']}", rect)
        title = c.create_text(x0 + 7, y0 + 4, text=self._clip(ev["title"], col_w),
                              anchor="nw", width=max(30, col_w - 12),
                              font=(UI_FONT, 8, "bold"), fill=fg)
        c.addtag_withtag("event", title)
        c.addtag_withtag(f"event:{ev['id']}", title)
        if h >= 31:
            tm_text = f"{orig_st:%H:%M}-{orig_en:%H:%M}"
            if orig_st.date() != orig_en.date():
                tm_text += " 跨天"
            tm = c.create_text(x0 + 7, y0 + 18,
                               text=tm_text, anchor="nw",
                               font=(UI_FONT, 7), fill=fg)
            c.addtag_withtag("event", tm)
            c.addtag_withtag(f"event:{ev['id']}", tm)

    def _draw_block(self, c: tk.Canvas, b: Dict[str, Any], d: date,
                    x0: float, col_w: float) -> None:
        st = C.from_iso(b["start"])
        en = C.from_iso(b["end"])
        if not st or not en or st.date() != d:
            return
        day0 = datetime.combine(d, time(0, 0))
        st = max(st, day0 + timedelta(hours=C.DAY_START_HOUR))
        en = min(en, day0 + timedelta(days=1))
        if en <= st:
            return
        y0, y1 = self._y(st), self._y(en)
        h = max(18.0, y1 - y0)
        selected = (self._selected_block_id == int(b["id"]))
        rect = c.create_rectangle(x0 + 3, y0 + 1, x0 + col_w - 4, y0 + h,
                                  fill="#E4FBEA", outline="#34A853" if selected else "#62C97A",
                                  width=2 if selected else 1)
        c.addtag_withtag("block", rect)
        c.addtag_withtag(f"block:{b['id']}", rect)
        bar = c.create_rectangle(x0 + 3, y0 + 1, x0 + 6, y0 + h, fill="#1F9D45", outline="")
        c.addtag_withtag("block", bar)
        c.addtag_withtag(f"block:{b['id']}", bar)
        text = c.create_text(x0 + 10, y0 + 4, text=self._clip(b["task_title"], col_w),
                             anchor="nw", width=max(28, col_w - 18),
                             font=(UI_FONT, 8, "bold"), fill="#176B2C")
        c.addtag_withtag("block", text)
        c.addtag_withtag(f"block:{b['id']}", text)
        if h >= 31:
            sub = c.create_text(x0 + 10, y0 + 18, text=f"{st:%H:%M}-{en:%H:%M}",
                                anchor="nw", font=(UI_FONT, 7), fill="#4D8055")
            c.addtag_withtag("block", sub)
            c.addtag_withtag(f"block:{b['id']}", sub)

    def _clip(self, text: str, col_w: float) -> str:
        n = max(4, int((col_w - 16) / 7.2))
        return text if len(text) <= n else text[: max(1, n - 1)] + "…"

    # -- 拖任务 -------------------------------------------------------------
    def _task_press(self, event) -> None:
        idx = self.task_list.nearest(event.y)
        box = self.task_list.bbox(idx) if idx >= 0 else None
        if not box or not (box[1] <= event.y <= box[1] + box[3]):
            return
        self.task_list.selection_clear(0, "end")
        self.task_list.selection_set(idx)
        self.task_list.activate(idx)
        self._drag_task = self.task_rows[idx] if idx < len(self.task_rows) else None
        self._task_press_xy = (event.x_root, event.y_root)
        self._task_ghost = None

    def _task_motion(self, event) -> None:
        if not self._drag_task:
            return
        if self._task_ghost is None:
            if abs(event.x_root - self._task_press_xy[0]) + abs(event.y_root - self._task_press_xy[1]) < 6:
                return
            g = tk.Toplevel(self)
            g.overrideredirect(True)
            g.attributes("-topmost", True)
            tk.Label(g, text=" " + self._drag_task["title"] + " ", bg=ACCENT_SOFT,
                     fg=ACCENT, font=(UI_FONT, 9, "bold"), bd=1, relief="solid",
                     padx=8, pady=4).pack()
            self._task_ghost = g
        self._task_ghost.geometry(f"+{event.x_root + 10}+{event.y_root + 8}")

    def _task_release(self, event) -> None:
        task = self._drag_task
        ghost = self._task_ghost
        self._drag_task = None
        self._task_ghost = None
        if ghost is not None:
            ghost.destroy()
        if not task:
            return
        target = self._drop_target(event.x_root, event.y_root)
        if not target:
            self._set_status("请把任务拖到右侧时间格内再松手。", True)
            return
        d, st = target
        st, en = self._fit_duration(st, C.BLOCK_DEFAULT_MIN)
        conflicts = self.store.block_conflicts(C.to_iso(st), C.to_iso(en))
        if conflicts:
            self._set_status(self._conflict_text(conflicts, st, en) + "，未创建。", True)
            return
        bid = self.store.save_block({"task_id": task["id"], "start": C.to_iso(st), "end": C.to_iso(en)})
        self._selected_block_id = bid
        self.app.refresh()
        self._set_status(f"已为“{task['title']}”预留 {st:%H:%M}-{en:%H:%M}。")

    def _fit_duration(self, st: datetime, minutes: int) -> tuple:
        day0 = datetime.combine(st.date(), time(0, 0))
        day1 = day0 + timedelta(days=1)
        en = st + timedelta(minutes=minutes)
        if en > day1:
            st = day1 - timedelta(minutes=minutes)
            en = day1
        return st, en

    def _drop_target(self, x_root: int, y_root: int) -> Optional[tuple]:
        c = self.tl_canvas
        x = x_root - c.winfo_rootx()
        y = y_root - c.winfo_rooty()
        if x < 0 or y < 0 or x >= c.winfo_width() or y >= c.winfo_height():
            return None
        cx = c.canvasy(y)
        days = self._days()
        w = c.winfo_width()
        col_w = max(40.0, (w - TL_GUTTER) / len(days))
        if x < TL_GUTTER:
            return None
        idx = int((x - TL_GUTTER) // col_w)
        idx = max(0, min(idx, len(days) - 1))
        minutes = C.DAY_START_HOUR * 60 + (cx - TL_TOP_PAD) / TL_PX_PER_MIN
        minutes = int(round(minutes / C.BLOCK_STEP_MIN) * C.BLOCK_STEP_MIN)
        minutes = max(C.DAY_START_HOUR * 60, min(minutes, (C.DAY_END_HOUR - 1) * 60))
        st = datetime.combine(days[idx], time(0, 0)) + timedelta(minutes=minutes)
        return days[idx], st

    # -- 拖阻断 -------------------------------------------------------------
    def _block_at(self, x: int, y: int) -> Optional[Dict[str, Any]]:
        item = self.tl_canvas.find_withtag("current")
        if not item:
            return None
        for tag in self.tl_canvas.gettags(item):
            if tag.startswith("block:"):
                try:
                    bid = int(tag.split(":", 1)[1])
                except ValueError:
                    continue
                for b in self.blocks:
                    if int(b["id"]) == bid:
                        return b
        return None

    def _event_at(self) -> Optional[Dict[str, Any]]:
        item = self.tl_canvas.find_withtag("current")
        if not item:
            return None
        for tag in self.tl_canvas.gettags(item):
            if tag.startswith("event:"):
                try:
                    eid = int(tag.split(":", 1)[1])
                except ValueError:
                    continue
                for ev in self.events:
                    if int(ev["id"]) == eid:
                        return ev
        return None

    def _canvas_press(self, event) -> None:
        b = self._block_at(event.x, event.y)
        self._block_candidate = None
        if b:
            st = C.from_iso(b["start"])
            # event.y 是视口坐标，须先过 canvasy 换成画布坐标，滚动后抓取才不跳位
            grab = (self.tl_canvas.canvasy(event.y) - self._y(st)) / TL_PX_PER_MIN if st else 0
            self._drag_block = {"block": b, "grab": max(0, grab),
                                "press": (event.x_root, event.y_root)}
            self._block_press = (event.x_root, event.y_root)
            self._selected_block_id = int(b["id"])
            self._set_status(f"已选中“{b['task_title']}”的阻断，拖动可改时间。")
        else:
            self._drag_block = None
            self._selected_block_id = None

    def _canvas_motion(self, event) -> None:
        if not self._drag_block:
            return
        if abs(event.x_root - self._block_press[0]) + abs(event.y_root - self._block_press[1]) < 5:
            return
        b = self._drag_block["block"]
        c = self.tl_canvas
        x = event.x_root - c.winfo_rootx()
        y = event.y_root - c.winfo_rooty()
        days = self._days()
        w = c.winfo_width()
        col_w = max(40.0, (w - TL_GUTTER) / len(days))
        idx = int((x - TL_GUTTER) // col_w)
        idx = max(0, min(idx, len(days) - 1))
        cx = c.canvasy(y)
        minutes = (C.DAY_START_HOUR * 60 + (cx - TL_TOP_PAD) / TL_PX_PER_MIN
                   - self._drag_block["grab"])
        minutes = int(round(minutes / C.BLOCK_STEP_MIN) * C.BLOCK_STEP_MIN)
        st = datetime.combine(days[idx], time(0, 0)) + timedelta(minutes=minutes)
        dur = int((C.from_iso(b["end"]) - C.from_iso(b["start"])).total_seconds() // 60)
        st, en = self._fit_duration(st, max(C.BLOCK_STEP_MIN, dur))
        # 限制在 06:00-24:00
        day0 = datetime.combine(st.date(), time(0, 0)) + timedelta(hours=C.DAY_START_HOUR)
        if st < day0:
            st, en = self._fit_duration(day0, dur)
        self._block_candidate = {"start": st, "end": en}
        c.delete("drag_preview")
        x0 = TL_GUTTER + idx * col_w
        y0, y1 = self._y(st), self._y(en)
        c.create_rectangle(x0 + 3, y0 + 1, x0 + col_w - 4, y1, outline=ACCENT, width=2,
                           dash=(4, 3), tags=("drag_preview",))
        c.create_text(x0 + 6, y0 + 3, text=f"{st:%H:%M}", anchor="nw",
                      font=(UI_FONT, 8, "bold"), fill=ACCENT, tags=("drag_preview",))

    def _canvas_release(self, event) -> None:
        drag = self._drag_block
        candidate = self._block_candidate
        self._drag_block = None
        self._block_candidate = None
        self.tl_canvas.delete("drag_preview")
        if not drag:
            return
        b = drag["block"]
        if not candidate:
            self._set_status(f"已选中“{b['task_title']}”的阻断。")
            return
        st, en = candidate["start"], candidate["end"]
        conflicts = self.store.block_conflicts(C.to_iso(st), C.to_iso(en),
                                               exclude_id=int(b["id"]))
        if conflicts:
            self._set_status(self._conflict_text(conflicts, st, en) + "，已还原。", True)
            self._redraw()
            return
        self.store.save_block({"id": b["id"], "task_id": b["task_id"],
                               "start": C.to_iso(st), "end": C.to_iso(en)})
        self.app.refresh()
        self._set_status(f"阻断已移到 {st:%m-%d %H:%M}-{en:%H:%M}。")

    def _canvas_double(self, event) -> None:
        b = self._block_at(event.x, event.y)
        if b:
            task = self.store.get_event(int(b["task_id"]))
            if task:
                self._edit_event(task)
            return
        ev = self._event_at()
        if ev:
            self._edit_event(ev)

    def _canvas_right(self, event) -> None:
        b = self._block_at(event.x, event.y)
        if not b:
            return
        self._menu_block_id = int(b["id"])
        self._selected_block_id = int(b["id"])
        self._redraw()
        try:
            self.block_menu.tk_popup(event.x_root, event.y_root)
        finally:
            self.block_menu.grab_release()

    def _open_block_task(self) -> None:
        if self._menu_block_id is None:
            return
        b = next((x for x in self.blocks if int(x["id"]) == self._menu_block_id), None)
        if not b:
            return
        task = self.store.get_event(int(b["task_id"]))
        if task:
            self._edit_event(task)

    def _set_block_duration(self, minutes: int) -> None:
        b = next((x for x in self.blocks if int(x["id"]) == self._menu_block_id), None)
        if not b:
            return
        st = C.from_iso(b["start"])
        if not st:
            return
        st, en = self._fit_duration(st, minutes)
        conflicts = self.store.block_conflicts(C.to_iso(st), C.to_iso(en),
                                               exclude_id=int(b["id"]))
        if conflicts:
            self._set_status(self._conflict_text(conflicts, st, en) + "，未修改。", True)
            return
        self.store.save_block({"id": b["id"], "task_id": b["task_id"],
                               "start": C.to_iso(st), "end": C.to_iso(en)})
        self.reload_data()
        self._set_status(f"阻断时长改为 {minutes} 分钟。")

    def _delete_block(self) -> None:
        if self._menu_block_id is None:
            return
        self.store.delete_block(self._menu_block_id)
        self._selected_block_id = None
        self.reload_data()
        self._set_status("已移除阻断，任务本身不变。")

    def _edit_event(self, ev: Dict[str, Any]) -> None:
        EventDialog(self, kind=ev["kind"], event=ev, on_saved=self._after_event)

    def _after_event(self, eid: int) -> None:
        self.app.refresh()
        self._set_status("已保存；时间轴已同步。")

    def _task_double(self, event) -> None:
        idx = self.task_list.nearest(event.y)
        box = self.task_list.bbox(idx) if idx >= 0 else None
        if not box or not (box[1] <= event.y <= box[1] + box[3]):
            return
        if idx < len(self.task_rows):
            self._edit_event(self.task_rows[idx])

    # -- 其它 ---------------------------------------------------------------
    def _on_wheel(self, event) -> None:
        box = self.tl_canvas.bbox("all")
        if box and box[3] > self.tl_canvas.winfo_height():
            self.tl_canvas.yview_scroll(int(-event.delta / 120), "units")
        return "break"  # 阻断向 Toplevel 传播，避免同一次滚轮滚两遍

    def _conflict_text(self, conflicts: List[Dict[str, Any]], st: datetime, en: datetime) -> str:
        first = conflicts[0]
        return f"{st:%H:%M}-{en:%H:%M} 与{first['type']}“{first['title']}”冲突"

    def _set_status(self, text: str, error: bool = False) -> None:
        self.status_lbl.configure(text=text, fg=RED if error else SUB)

    def _close(self) -> None:
        try:
            self.app.timeline_win = None
        except Exception:
            pass
        self.destroy()


# ---------------------------------------------------------------------------
# 新建 / 编辑对话框
# ---------------------------------------------------------------------------

class QuickAddDialog(tk.Toplevel):
    """一句话新建：解析日期、时间、标题、地点和重复规则，再进编辑窗核对。"""

    def __init__(self, app: App, on_saved=None):
        super().__init__(app)
        self.app = app
        self.on_saved = on_saved
        self.title("快速新建")
        self.configure(bg=CARD)
        self.resizable(True, True)
        self.transient(app)
        self.grab_set()
        self.kind_var = tk.StringVar(value=C.KIND_MEETING)
        self.text_var = tk.StringVar()
        self.msg_var = tk.StringVar(value="")
        self._build()
        fit_dialog(self, app, pref_w=560, min_w=520, min_h=230)
        self.wait_visibility()
        self.entry.focus_set()

    def _build(self) -> None:
        body = tk.Frame(self, bg=CARD)
        body.pack(fill="both", expand=True, padx=18, pady=(12, 4))

        label(body, "输入一句话", 9, True, SUB).pack(anchor="w")
        self.entry = ttk.Entry(body, textvariable=self.text_var, width=54)
        self.entry.pack(fill="x", pady=(4, 4))
        label(body, "例：明天下午3点 项目周会 / 每天 9:00 站会 / 每周五 10:00 周例会 / 每月1号 9点 提交月报",
              9, False, SUB, wraplength=520, justify="left").pack(anchor="w")

        kind_row = tk.Frame(body, bg=CARD)
        kind_row.pack(anchor="w", pady=(10, 0))
        label(kind_row, "类型", 9, False, SUB).pack(side="left", padx=(0, 6))
        for val, txt in ((C.KIND_MEETING, "会议"), (C.KIND_TASK, "任务")):
            ttk.Radiobutton(kind_row, text=txt, value=val, variable=self.kind_var).pack(
                side="left", padx=(0, 14))

        self.msg_lbl = tk.Label(body, textvariable=self.msg_var, font=(UI_FONT, 9),
                                fg=RED, bg=CARD, anchor="w", justify="left", wraplength=500)
        self.msg_lbl.pack(fill="x", pady=(8, 0))

        foot = tk.Frame(self, bg=CARD)
        foot.pack(side="bottom", fill="x", padx=18, pady=(4, 16))
        ttk.Button(foot, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(foot, text="识别并打开", style="Accent.TButton",
                   command=self._go).pack(side="right", padx=(0, 8))

        self.entry.bind("<Return>", lambda e: self._go())
        self.bind("<Escape>", lambda e: self.destroy())

    def _go(self) -> None:
        text = self.text_var.get().strip()
        if not text:
            self.msg_var.set("先输入一句话，例如“明天下午3点 项目周会”。")
            return
        draft = C.parse_quick(text, self.kind_var.get())
        if not draft.get("start"):
            warn = (draft.get("warnings") or ["没识别到日期。"])[0]
            self.msg_var.set(warn + " 试试“明天下午3点 项目周会”。")
            return
        self.grab_release()
        self.destroy()
        EventDialog(self.app, kind=draft["kind"], draft=draft, on_saved=self.on_saved)



class SeriesEndDialog(tk.Toplevel):
    """结束重复组：保留本场 / 从本场起结束 / 连历史一起删除。

    重复条目在库里是展开后的独立行，只删一行不会影响后续场次；
    这里按重复组统一处理，避免用户一条条删。
    """

    def __init__(self, app: App, event: Dict[str, Any], on_done=None):
        super().__init__(app)
        self.app = app
        self.event = event
        self.on_done = on_done
        self.sid = event.get("series_id") or ""
        self.info = app.store.series_info(self.sid)
        self.counts = app.store.series_end_preview(self.sid, int(event["id"]))
        self.title("结束重复")
        self.configure(bg=CARD)
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()
        self._build()
        fit_dialog(self, app, pref_w=580, min_w=540, min_h=300)
        self.wait_visibility()

    def _build(self) -> None:
        foot = tk.Frame(self, bg=CARD)
        foot.pack(side="bottom", fill="x", padx=20, pady=(6, 16))
        ttk.Button(foot, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(foot, text="确定", style="Accent.TButton",
                   command=self._confirm).pack(side="right", padx=(0, 8))

        body = tk.Frame(self, bg=CARD)
        body.pack(fill="both", expand=True, padx=20, pady=(16, 6))

        title = self.info.get("title") or self.event.get("title") or "重复日程"
        rule = C.REPEAT_LABEL.get(self.info.get("rule") or self.event.get("repeat") or "", "重复")
        label(body, title, 12, True).pack(anchor="w")
        skip_txt = ""
        if self.info.get("skip_nonwork"):
            cn = self.info.get("calendar_names") or []
            skip_txt = (" · 跳过周末和节假日（" + "、".join(cn) + "）") if cn \
                else " · 跳过周末（未选节假日）"
        stat = (f"{rule} · 同系列 {self.info['total']} 场" + skip_txt
                + f"（待办 {self.info['pending']} / 已完成 {self.info['done']}"
                f" / 已取消 {self.info['cancelled']}）")
        label(body, stat, 9, False, SUB).pack(anchor="w", pady=(2, 0))

        if self.info.get("ended"):
            label(body, f"这一组已于 {(self.info.get('ended') or '')[:10]} 结束，"
                        f"以下操作只影响仍保留的记录。", 9, False, AMBER).pack(anchor="w", pady=(6, 0))

        box = tk.Frame(body, bg=CARD)
        box.pack(fill="x", pady=(14, 0))
        self.mode_var = tk.StringVar(value=self._default_mode())
        kept = self.counts["total"] - self.counts["after"]
        self._radio(box, "after",
                    f"结束本次之后：保留本场及之前共 {kept} 场，"
                    f"移除后续 {self.counts['after']} 场待办",
                    enabled=self.counts["after"] > 0)
        self._radio(box, "from",
                    f"结束本次及以后：本场一并移除，共移除 {self.counts['from']} 场待办",
                    enabled=self.counts["from"] > 0)
        self._radio(box, "all",
                    f"删除整个重复组：移除全部 {self.counts['all']} 场（含已完成与历史记录）",
                    enabled=self.counts["all"] > 0)

        label(body, "已完成、已取消的历史场次不会被结束操作删掉；删除整个重复组才会一并清除。",
              9, False, SUB, wraplength=520, justify="left").pack(anchor="w", pady=(12, 0))

        self.bind("<Escape>", lambda e: self.destroy())
        self.bind("<Return>", lambda e: self._confirm())

    def _radio(self, parent: tk.Frame, mode: str, text: str, enabled: bool = True) -> None:
        rb = ttk.Radiobutton(parent, text=text, value=mode, variable=self.mode_var)
        rb.pack(anchor="w", pady=3)
        if not enabled:
            rb.state(["disabled"])

    def _default_mode(self) -> str:
        if self.counts["after"] > 0:
            return "after"
        if self.counts["from"] > 0:
            return "from"
        return "all"

    def _confirm(self) -> None:
        mode = self.mode_var.get()
        n = self.counts.get(mode, 0)
        if n <= 0:
            messagebox.showinfo(APP_TITLE, "所选方式没有可移除的场次。", parent=self)
            return
        if mode == "all":
            msg = f"将删除整个重复组的 {n} 场日程（含已完成与历史记录），此操作不可撤销。继续？"
        else:
            msg = (f"将移除 {n} 场待办，保留 {self.counts['total'] - n} 场记录。"
                   f"此操作不可撤销。继续？")
        if not messagebox.askyesno(APP_TITLE, msg, parent=self):
            return
        try:
            res = self.app.store.end_series(self.sid, mode=mode,
                                            anchor_id=int(self.event["id"]))
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"结束重复失败：{exc}", parent=self)
            return
        self.grab_release()
        self.destroy()
        action = {"after": "已结束本次之后的重复", "from": "已结束本次及以后的重复",
                  "all": "已删除整个重复组"}.get(mode, "已结束重复")
        if callable(self.on_done):
            self.on_done(f"{action}，共 {res['removed']} 场")


class EventDialog(tk.Toplevel):
    def __init__(self, app: App, kind: str = C.KIND_MEETING,
                 event: Optional[Dict[str, Any]] = None, on_saved=None,
                 draft: Optional[Dict[str, Any]] = None):
        super().__init__(app)
        self.app = app
        self.event = event
        self._draft = draft or {}
        self.kind = event["kind"] if event else (self._draft.get("kind") or kind)
        self.on_saved = on_saved
        self._edit_mode = bool(event)
        self._meeting_rows: List[Any] = []
        if event:
            self.title("编辑任务" if self.kind == C.KIND_TASK else "编辑会议")
        else:
            self.title("新建任务" if self.kind == C.KIND_TASK else "新建会议")
        self.configure(bg=CARD)
        self.resizable(True, True)
        self.transient(app)
        self.grab_set()
        self._build()
        fit_dialog(self, app, pref_w=580, min_w=540, min_h=420)
        self.wait_visibility()

    def _sync_scroll(self, body, canvas, vbar, body_id) -> None:
        canvas.itemconfigure(body_id, width=canvas.winfo_width())
        canvas.configure(scrollregion=canvas.bbox("all"))
        need = body.winfo_reqheight() > canvas.winfo_height() + 2
        if need and not vbar.winfo_ismapped():
            vbar.pack(side="right", fill="y")
        elif not need and vbar.winfo_ismapped():
            vbar.pack_forget()

    def _on_wheel(self, event) -> None:
        box = self._canvas.bbox("all")
        if box and box[3] > self._canvas.winfo_height():
            self._canvas.yview_scroll(int(-event.delta / 120), "units")

    def _build(self) -> None:
        pad = {"padx": 18, "pady": 6}
        foot = tk.Frame(self, bg=CARD)
        foot.pack(side="bottom", fill="x", padx=18, pady=(6, 16))
        outer = tk.Frame(self, bg=CARD)
        outer.pack(fill="both", expand=True, padx=0, pady=(12, 0))
        self._canvas = tk.Canvas(outer, bg=CARD, highlightthickness=0, bd=0,
                                 width=540, height=260)
        self._vbar = ttk.Scrollbar(outer, orient="vertical", command=self._canvas.yview)
        self._canvas.configure(yscrollcommand=self._vbar.set)
        self._canvas.pack(side="left", fill="both", expand=True)
        body = tk.Frame(self._canvas, bg=CARD)
        self._body = body
        body.columnconfigure(1, weight=1)
        body_id = self._canvas.create_window((0, 0), window=body, anchor="nw")
        body.bind("<Configure>",
                  lambda e: self._sync_scroll(body, self._canvas, self._vbar, body_id))
        self._canvas.bind("<Configure>",
                          lambda e: self._sync_scroll(body, self._canvas, self._vbar, body_id))
        self.bind("<MouseWheel>", self._on_wheel)

        self.kind_var = tk.StringVar(value=self.kind)
        src = self.event if self.event else self._draft
        r = 0
        warnings = list((self._draft.get("warnings") or [])) if not self.event else []
        if warnings:
            tk.Label(body, text="识别提示：" + "；".join(warnings), font=(UI_FONT, 9),
                     fg=AMBER, bg=SOON_BG, anchor="w", justify="left",
                     wraplength=500, padx=8, pady=4).grid(
                row=r, column=0, columnspan=2, sticky="ew", padx=18, pady=(4, 0))
            r += 1
        if self._edit_mode:
            label(body, "类型").grid(row=r, column=0, sticky="w", **pad)
            kind_row = tk.Frame(body, bg=CARD)
            kind_row.grid(row=r, column=1, sticky="w", **pad)
            for val, txt in ((C.KIND_MEETING, "会议"), (C.KIND_TASK, "任务")):
                ttk.Radiobutton(kind_row, text=txt, value=val, variable=self.kind_var,
                                command=self._sync_kind).pack(side="left", padx=(0, 12))
            r += 1

        label(body, "标题").grid(row=r, column=0, sticky="w", **pad)
        self.title_var = tk.StringVar(value=src.get("title", ""))
        ent = ttk.Entry(body, textvariable=self.title_var, width=42)
        ent.grid(row=r, column=1, sticky="ew", **pad)
        ent.focus_set()

        r += 1
        label(body, "开始").grid(row=r, column=0, sticky="w", **pad)
        start_row = tk.Frame(body, bg=CARD)
        start_row.grid(row=r, column=1, sticky="ew", **pad)
        self.start_var = tk.StringVar(value=src.get("start", ""))
        ttk.Entry(start_row, textvariable=self.start_var, width=22).pack(side="left")
        label(start_row, "如 2026-11-20 14:00", 9, False, SUB).pack(side="left", padx=(8, 0))
        quick = tk.Frame(body, bg=CARD)
        r += 1
        quick.grid(row=r, column=1, sticky="w", padx=18, pady=(0, 2))
        for txt, delta in (("今天", 0), ("明天", 1), ("后天", 2)):
            tk.Button(quick, text=txt, font=(UI_FONT, 9), bd=0, relief="flat", bg=CHIP_BG,
                      fg=SUB, activebackground=ACCENT_SOFT, activeforeground=ACCENT_TEXT,
                      padx=8, pady=2, cursor="hand2",
                      command=lambda d=delta: self._quick_date(d)).pack(side="left", padx=(0, 6))
        tk.Button(quick, text="整点 09:00", font=(UI_FONT, 9), bd=0, relief="flat", bg=CHIP_BG,
                  fg=SUB, activebackground=ACCENT_SOFT, activeforeground=ACCENT_TEXT,
                  padx=8, pady=2, cursor="hand2",
                  command=lambda: self._quick_time(9, 0)).pack(side="left", padx=(0, 6))
        tk.Button(quick, text="14:00", font=(UI_FONT, 9), bd=0, relief="flat", bg=CHIP_BG,
                  fg=SUB, activebackground=ACCENT_SOFT, activeforeground=ACCENT_TEXT,
                  padx=8, pady=2, cursor="hand2",
                  command=lambda: self._quick_time(14, 0)).pack(side="left")

        r += 1
        self.end_lbl = label(body, "结束")
        self.end_lbl.grid(row=r, column=0, sticky="w", **pad)
        self.end_var = tk.StringVar(value=src.get("end", ""))
        self.end_ent = ttk.Entry(body, textvariable=self.end_var, width=22)
        self.end_ent.grid(row=r, column=1, sticky="w", **pad)

        r += 1
        label(body, "重复").grid(row=r, column=0, sticky="w", **pad)
        rep_row = tk.Frame(body, bg=CARD)
        rep_row.grid(row=r, column=1, sticky="w", **pad)
        self._existing_series = bool(self._edit_mode and self.event.get("series_id"))
        if self._existing_series:
            self.repeat_var = tk.StringVar(
                value=C.REPEAT_LABEL.get(self.event.get("repeat") or "", "不重复"))
            self.repeat_box = ttk.Combobox(
                rep_row, textvariable=self.repeat_var, state="disabled", width=10,
                values=[self.repeat_var.get()])
            self.repeat_box.pack(side="left")
            self.repeat_hint = label(rep_row, "", 9, False, SUB)
            self.repeat_hint.pack(side="left", padx=(10, 0))
        else:
            self.repeat_var = tk.StringVar(
                value=C.REPEAT_LABEL.get(src.get("repeat") or "", "不重复"))
            self.repeat_box = ttk.Combobox(
                rep_row, textvariable=self.repeat_var, state="readonly", width=10,
                values=[txt for _, txt in C.REPEAT_OPTIONS])
            self.repeat_box.pack(side="left")
            self.repeat_hint = label(rep_row, "", 9, False, SUB)
            self.repeat_hint.pack(side="left", padx=(10, 0))
            self.repeat_box.bind("<<ComboboxSelected>>", lambda e: self._sync_repeat())

        r += 1
        self.skip_row = tk.Frame(body, bg=CARD)
        self.skip_row.grid(row=r, column=1, sticky="w", padx=18, pady=(0, 2))
        self.skip_nonwork_var = tk.BooleanVar(value=False)
        self.skip_nonwork_chk = ttk.Checkbutton(
            self.skip_row, text="跳过周末和节假日",
            variable=self.skip_nonwork_var, command=self._sync_repeat)
        self.skip_nonwork_chk.pack(side="left")
        self.skip_note = label(self.skip_row, "", 9, False, SUB)
        self.skip_note.pack(side="left", padx=(8, 0))

        r += 1
        self.cal_row = tk.Frame(body, bg=CARD)
        self.cal_row.grid(row=r, column=1, sticky="w", padx=18, pady=(0, 2))
        label(self.cal_row, "适用节假日：", 9, False, SUB).pack(side="left")
        self.cal_vars: Dict[str, tk.BooleanVar] = {}
        for cal in self.app.store.list_calendars():
            var = tk.BooleanVar(value=True)
            self.cal_vars[cal["id"]] = var
            ttk.Checkbutton(self.cal_row, text=cal["name"], variable=var,
                            command=self._sync_repeat).pack(side="left", padx=(0, 10))
        if not self.cal_vars:
            label(self.cal_row, "（在 设置 → 节假日安排 导入）", 9, False, SUB).pack(side="left")
        self.cal_row.grid_remove()

        r += 1
        lbl = label(body, "地点")
        lbl.grid(row=r, column=0, sticky="w", **pad)
        self.loc_var = tk.StringVar(value=src.get("location", ""))
        w = ttk.Entry(body, textvariable=self.loc_var, width=42)
        w.grid(row=r, column=1, sticky="ew", **pad)
        self._meeting_rows.append((lbl, w))

        r += 1
        lbl = label(body, "链接")
        lbl.grid(row=r, column=0, sticky="w", **pad)
        self.link_var = tk.StringVar(value=src.get("link") or C.event_link(src))
        w = ttk.Entry(body, textvariable=self.link_var, width=42)
        w.grid(row=r, column=1, sticky="ew", **pad)
        self._meeting_rows.append((lbl, w))

        r += 1
        lbl = label(body, "召集人")
        lbl.grid(row=r, column=0, sticky="w", **pad)
        self.org_var = tk.StringVar(value=src.get("organizer", ""))
        w = ttk.Entry(body, textvariable=self.org_var, width=42)
        w.grid(row=r, column=1, sticky="ew", **pad)
        self._meeting_rows.append((lbl, w))

        r += 1
        lbl = label(body, "参会人")
        lbl.grid(row=r, column=0, sticky="w", **pad)
        self.att_var = tk.StringVar(value=src.get("attendees", ""))
        w = ttk.Entry(body, textvariable=self.att_var, width=42)
        w.grid(row=r, column=1, sticky="ew", **pad)
        self._meeting_rows.append((lbl, w))

        r += 1
        label(body, "项目").grid(row=r, column=0, sticky="w", **pad)
        self.project_var = tk.StringVar(value=src.get("project", ""))
        ttk.Entry(body, textvariable=self.project_var, width=42).grid(
            row=r, column=1, sticky="ew", **pad)

        r += 1
        label(body, "标签").grid(row=r, column=0, sticky="w", **pad)
        self.tags_var = tk.StringVar(value=src.get("tags", ""))
        ttk.Entry(body, textvariable=self.tags_var, width=42).grid(
            row=r, column=1, sticky="ew", **pad)
        label(body, "多个标签用逗号分隔", 9, False, SUB).grid(
            row=r, column=1, sticky="w", padx=(18, 0), pady=(0, 2))

        r += 1
        if self._edit_mode and self.event.get("series_id"):
            self.apply_series_var = tk.BooleanVar(value=False)
            ttk.Checkbutton(body, text="应用到整组（同系列日程；各场时间保留）",
                            variable=self.apply_series_var).grid(
                row=r, column=1, sticky="w", **pad)
            r += 1

        r += 1
        label(body, "提醒").grid(row=r, column=0, sticky="nw", **pad)
        rem_wrap = tk.Frame(body, bg=CARD)
        rem_wrap.grid(row=r, column=1, sticky="w", **pad)
        remind_str = src.get("remind")
        if remind_str is None:
            remind_str = self.app.store.default_remind()
        active = {int(x) for x in str(remind_str).split(",") if x.strip().lstrip("-").isdigit()}
        self.remind_vars: Dict[int, tk.BooleanVar] = {}
        for i, (name, minutes) in enumerate(C.REMIND_PRESETS):
            var = tk.BooleanVar(value=minutes in active)
            self.remind_vars[minutes] = var
            ttk.Checkbutton(rem_wrap, text=name, variable=var,
                            command=lambda m=minutes: self._toggle_remind(m)).grid(
                row=i // 3, column=i % 3, sticky="w", padx=(0, 14), pady=2)

        r += 1
        label(body, "优先级").grid(row=r, column=0, sticky="w", **pad)
        self.prio_var = tk.StringVar(value=src.get("priority", "normal"))
        prio_row = tk.Frame(body, bg=CARD)
        prio_row.grid(row=r, column=1, sticky="w", **pad)
        for val, txt in (("high", "高"), ("normal", "普通"), ("low", "低")):
            ttk.Radiobutton(prio_row, text=txt, value=val, variable=self.prio_var).pack(
                side="left", padx=(0, 12))

        r += 1
        label(body, "备注").grid(row=r, column=0, sticky="nw", **pad)
        self.note_text = tk.Text(body, height=4, width=42, font=(UI_FONT, 10), wrap="word",
                                 relief="solid", bd=1, highlightthickness=0)
        self.note_text.grid(row=r, column=1, sticky="ew", **pad)
        if src.get("note"):
            self.note_text.insert("1.0", src["note"])

        ttk.Button(foot, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(foot, text="保存", style="Accent.TButton",
                   command=self._save).pack(side="right", padx=(0, 8))
        self.bind("<Escape>", lambda e: self.destroy())
        self.bind("<Control-Return>", lambda e: self._save())
        self.update_idletasks()
        self._sync_kind()

    def _sync_kind(self) -> None:
        self.kind = self.kind_var.get()
        is_task = self.kind == C.KIND_TASK
        self.end_lbl.configure(text="截止" if is_task else "结束")
        for lbl, widget in self._meeting_rows:
            if is_task:
                lbl.grid_remove()
                widget.grid_remove()
            else:
                lbl.grid()
                widget.grid()
        if self._edit_mode:
            self.title("编辑任务" if is_task else "编辑会议")
        self.update_idletasks()
        # 任务少四行，窗口跟着收紧；会议内容多时在框内滚动
        self._canvas.configure(height=min(max(self._body.winfo_reqheight(), 260), 520))
        self._sync_repeat()

    def _selected_repeat(self) -> str:
        if not hasattr(self, "repeat_var"):
            return ""
        if self._existing_series:
            return self.event.get("repeat") or ""
        txt = self.repeat_var.get()
        for code, label_txt in C.REPEAT_OPTIONS:
            if txt == label_txt:
                return code
        return ""

    def _selected_calendar_ids(self) -> List[str]:
        if not hasattr(self, "cal_vars"):
            return []
        return [cid for cid, var in self.cal_vars.items() if var.get()]

    def _sync_repeat(self) -> None:
        if self._existing_series:
            for w in (getattr(self, "skip_row", None), getattr(self, "cal_row", None)):
                if w is not None:
                    w.grid_remove()
            info = self.app.store.series_info(self.event.get("series_id") or "")
            txt = f"同系列 {info['total']} 场；单场编辑不会改重复规则"
            if info.get("skip_nonwork"):
                names = info.get("calendar_names") or []
                if names:
                    txt += f"；已跳过周末和节假日（{'、'.join(names)}）"
                else:
                    txt += "；已跳过周末（未选节假日）"
            if info.get("ended"):
                txt += "（该组已结束）"
            else:
                txt += "；停止重复用详情“结束重复…”"
            self.repeat_hint.configure(text=txt)
            return
        code = self._selected_repeat()
        if hasattr(self, "skip_row"):
            if code:
                self.skip_row.grid()
            else:
                self.skip_row.grid_remove()
        if hasattr(self, "cal_row"):
            if code and self.skip_nonwork_var.get():
                self.cal_row.grid()
            else:
                self.cal_row.grid_remove()
        if not code:
            self.repeat_hint.configure(text="只建 1 条")
            if hasattr(self, "skip_note"):
                self.skip_note.configure(text="")
            return
        n = C.REPEAT_COUNTS.get(code, 1)
        skip = bool(self.skip_nonwork_var.get()) if hasattr(self, "skip_nonwork_var") else False
        if skip:
            base = f"保存后扩展为 {n} 场（含本场）" if self._edit_mode else f"排满 {n} 条"
            cal_ids = self._selected_calendar_ids()
            cal_names = {c["id"]: c["name"] for c in self.app.store.list_calendars()}
            names = [cal_names.get(cid, cid) for cid in cal_ids]
            if names:
                hint = f"跳过周末和节假日（{'、'.join(names)}）；{base}"
            else:
                hint = f"跳过周末（未选节假日日历）；{base}"
            start_dt = C.parse_user_dt(self.start_var.get())
            if (start_dt and code in (C.REPEAT_WEEKLY, C.REPEAT_BIWEEKLY)
                    and not C.is_workday(start_dt.date(),
                                         self.app.store.holiday_map(cal_ids))):
                hint += "；开始日期是非工作日，该规则没有可生成的场次"
            self.skip_note.configure(text="节假日表按日历在 设置 → 节假日安排 导入")
        else:
            hint = f"按开始日期展开 {n} 条"
            if self._edit_mode:
                hint = f"保存后扩展为 {n} 场（含本场）"
            if code == C.REPEAT_MONTHLY:
                hint += "，月末自动取当月最后一天"
            if hasattr(self, "skip_note"):
                self.skip_note.configure(text="")
        limit = C.skip_lead_minutes(code)
        if limit and any(m >= limit for m, v in self.remind_vars.items() if v.get()):
            hint += "；" + C.REPEAT_LABEL.get(code, "") + "重复不用「提前 1 天」档"
        self.repeat_hint.configure(text=hint)

    def _toggle_remind(self, minutes: int) -> None:
        if not self.remind_vars[minutes].get():
            others = [m for m, v in self.remind_vars.items() if v.get()]
            if not others and minutes == 0:
                self.remind_vars[0].set(True)
        if hasattr(self, "repeat_hint"):
            self._sync_repeat()

    def _quick_date(self, delta: int) -> None:
        dt = C.parse_user_dt(self.start_var.get()) or datetime.now().replace(second=0, microsecond=0)
        dt = dt + timedelta(days=delta)
        self.start_var.set(dt.strftime(C.DT_FMT))

    def _quick_time(self, h: int, mi: int) -> None:
        dt = C.parse_user_dt(self.start_var.get()) or datetime.now()
        self.start_var.set(datetime.combine(dt.date(), time(h, mi)).strftime(C.DT_FMT))

    def _save(self) -> None:
        title = self.title_var.get().strip()
        if not title:
            messagebox.showwarning(APP_TITLE, "请填写标题。", parent=self)
            return
        start_dt = C.parse_user_dt(self.start_var.get())
        if not start_dt:
            messagebox.showwarning(APP_TITLE, "开始时间格式不对。\n可写：2026-11-20 14:00 / 11月20日 14:00 / 明天 9:30",
                                   parent=self)
            return
        end_dt = None
        if self.end_var.get().strip():
            end_dt = C.parse_user_dt(self.end_var.get(), default_date=start_dt.date())
            if not end_dt:
                messagebox.showwarning(APP_TITLE, "结束时间格式不对。", parent=self)
                return
            if end_dt < start_dt:
                messagebox.showwarning(APP_TITLE, "结束时间早于开始时间。", parent=self)
                return
        remind = ",".join(str(m) for m, v in sorted(self.remind_vars.items()) if v.get())
        link = self.link_var.get().strip()
        if link and not re.fullmatch(r"https?://[^\s\x00-\x1f\x7f]+", link, re.I):
            messagebox.showwarning(
                APP_TITLE, "链接需以 http:// 或 https:// 开头，且只能是一行（不含空格/换行）。",
                parent=self)
            return

        ev = dict(self.event if self.event else self._draft)
        ev.update({
            "title": title, "kind": self.kind, "start": C.to_iso(start_dt),
            "end": C.to_iso(end_dt), "location": self.loc_var.get(),
            "link": link,
            "organizer": self.org_var.get(), "attendees": self.att_var.get(),
            "note": self.note_text.get("1.0", "end").strip(),
            "priority": self.prio_var.get(), "remind": remind,
            "project": self.project_var.get().strip(),
            "tags": self.tags_var.get(),
        })
        if not self.event:
            ev["source"] = ev.get("source") or "manual"
            ev["status"] = "pending"

        repeat = self._selected_repeat()
        if self._edit_mode and self._existing_series:
            # 已在重复组里：单场保存不改规则；整组保存走上面的 update_series
            repeat = ""
        if self._edit_mode and self.event.get("series_id") and getattr(self, "apply_series_var", None) \
                and self.apply_series_var.get():
            try:
                count = self.app.store.update_series(self.event["series_id"], ev)
            except Exception as exc:
                messagebox.showerror(APP_TITLE, f"整组保存失败：{exc}", parent=self)
                return
            if hasattr(self.app, "status_left"):
                self.app.status_left.configure(text=f"已更新整组 {count} 场")
            if self.on_saved:
                self.on_saved(int(self.event["id"]))
            self.destroy()
            return

        skip_nonwork = False
        cal_ids: List[str] = []
        if repeat:
            # 编辑单条时也能把它扩展成一组：保留本场，按规则补后续场次
            n = C.REPEAT_COUNTS.get(repeat, 1)
            skip_nonwork = bool(getattr(self, "skip_nonwork_var", None)
                                and self.skip_nonwork_var.get())
            if skip_nonwork:
                cal_ids = self._selected_calendar_ids()
            cal_names = {c["id"]: c["name"] for c in self.app.store.list_calendars()}
            sel_names = [cal_names.get(cid, cid) for cid in cal_ids]
            extra = "，跳过周末和节假日"
            if sel_names:
                extra += f"（{'、'.join(sel_names)}）"
            elif skip_nonwork:
                extra = "，只跳过周末"
            if not skip_nonwork:
                extra = ""
            if self._edit_mode and not messagebox.askyesno(
                    APP_TITLE, f"将把当前日程扩展为 {n} 场（{C.REPEAT_LABEL.get(repeat, '重复')}{extra}），"
                    f"会新增 {n - 1} 条。继续？", parent=self):
                return
            series_id = C.new_series_id()
            times = C.series_times(start_dt, end_dt, repeat,
                                   skip_nonwork=skip_nonwork,
                                   holidays=self.app.store.holiday_map(cal_ids) if cal_ids else {})
            if not times:
                messagebox.showwarning(
                    APP_TITLE,
                    "按“跳过周末和节假日”规则没有可生成的场次。\n"
                    "每周/每两周重复按开始日期的星期展开，开始日期若是周末或节假日，"
                    "每一场都会被跳过。请改开始日期或取消勾选。", parent=self)
                return
            if len(times) < n:
                messagebox.showwarning(
                    APP_TITLE, f"按跳过规则只排到 {len(times)} 场（不足 {n} 场），"
                               f"请调整开始日期或取消勾选。", parent=self)
                return
        else:
            series_id = self.event.get("series_id", "") if self.event else ""
            times = [(start_dt, end_dt)]
        if not self._existing_series:
            ev["repeat"] = repeat
        ids: List[int] = []
        try:
            # 整组要么全部建成/更新，要么全部回滚；避免中途失败/断电留下半组
            with self.app.store.batch():
                for idx, (s, e) in enumerate(times):
                    item = dict(ev)
                    item["start"] = C.to_iso(s)
                    item["end"] = C.to_iso(e) if e else None
                    if series_id:
                        item["series_id"] = series_id
                    if idx > 0:
                        # 本场（第一条）沿用原 id 更新；后续新场次从待办开始
                        item.pop("id", None)
                        item["status"] = C.STATUS_PENDING
                    ids.append(self.app.store.save_event(item))
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"保存失败：{exc}", parent=self)
            return
        if repeat and series_id:
            # 登记重复组元数据，供“结束重复”判断整组范围与结束状态
            try:
                self.app.store.upsert_series(
                    series_id, title=ev.get("title"), rule=repeat,
                    head=C.to_iso(times[0][0]),
                    skip_nonwork=1 if skip_nonwork else 0,
                    calendars=",".join(cal_ids) if skip_nonwork else "")
            except Exception:
                pass
        if len(ids) > 1 and hasattr(self.app, "status_left"):
            rule_txt = C.REPEAT_LABEL.get(repeat, "重复")
            if skip_nonwork:
                if sel_names:
                    rule_txt += "·跳过周末和节假日（" + "、".join(sel_names) + "）"
                else:
                    rule_txt += "·跳过周末"
            if self._edit_mode:
                action = f"已扩展为 {len(ids)} 场（{rule_txt}）"
            else:
                action = f"已创建 {len(ids)} 条（{rule_txt}）"
            self.app.status_left.configure(text=action)
        if self.on_saved:
            self.on_saved(ids[0])
        self.destroy()


# ---------------------------------------------------------------------------
# 导入预览
# ---------------------------------------------------------------------------

class ImportDialog(tk.Toplevel):
    def __init__(self, app: App, cands: List[Dict[str, Any]], source_desc: str = "",
                 on_imported=None):
        super().__init__(app)
        self.app = app
        self.cands = [self._normalize(c) for c in cands]
        self.on_imported = on_imported
        self.title("导入预览")
        self.configure(bg=CARD)
        self.transient(app)
        self.grab_set()
        self.resizable(True, True)
        self._checked = {i: True for i in range(len(self.cands))}
        self._build(source_desc)
        self._mark_duplicates()
        for i, c in enumerate(self.cands):
            if not c.get("start") and any("所有场次都被排除" in w
                                           for w in (c.get("warnings") or [])):
                self._checked[i] = False
        self._refresh_rows()
        fit_dialog(self, app, pref_w=980, min_w=760, min_h=430)

    def _normalize(self, cand: Dict[str, Any]) -> Dict[str, Any]:
        ev = dict(cand)
        ev.setdefault("kind", C.KIND_MEETING)
        ev.setdefault("remind", self.app.store.default_remind())
        ev["status"] = "pending"
        ev.setdefault("source", "text")
        ev.setdefault("warnings", [])
        ev.setdefault("tz_unknown", [])
        return ev

    def _build(self, source_desc: str) -> None:
        foot = tk.Frame(self, bg=CARD)
        foot.pack(side="bottom", fill="x", padx=18, pady=(8, 16))
        top = tk.Frame(self, bg=CARD)
        top.pack(fill="x", padx=18, pady=(14, 6))
        label(top, f"识别到 {len(self.cands)} 条日程", 12, True).pack(anchor="w")
        label(top, f"{source_desc} · 勾选要导入的条目，导入后可在主界面继续修改",
              9, False, SUB).pack(anchor="w", pady=(2, 0))

        wrap = tk.Frame(self, bg=CARD)
        wrap.pack(fill="both", expand=True, padx=18, pady=6)
        wrap.columnconfigure(0, weight=1)
        wrap.rowconfigure(0, weight=1)
        cols = ("pick", "title", "start", "end", "place", "link", "warn", "source")
        self.tree = ttk.Treeview(wrap, columns=cols, show="headings", selectmode="browse")
        for key, txt, w in (("pick", "选择", 48), ("title", "标题", 230), ("start", "开始", 120),
                            ("end", "结束", 120), ("place", "地点", 140), ("link", "链接", 180),
                            ("warn", "提示", 210), ("source", "来源", 60)):
            self.tree.heading(key, text=txt)
            self.tree.column(key, width=w, anchor="center" if key in ("pick", "source") else "w")
        self.tree.grid(row=0, column=0, sticky="nsew")
        sb = ttk.Scrollbar(wrap, orient="vertical", command=self.tree.yview)
        sb.grid(row=0, column=1, sticky="ns")
        xb = ttk.Scrollbar(wrap, orient="horizontal", command=self.tree.xview)
        xb.grid(row=1, column=0, sticky="ew")
        self.tree.configure(yscrollcommand=sb.set, xscrollcommand=xb.set)
        self.tree.bind("<Button-1>", self._on_click)
        self.tree.bind("<space>", lambda e: self._toggle_focus())
        self.tree.tag_configure("dup", background="#FFF0CE", foreground="#805500")
        self.tree.tag_configure("fill", background=AQUA_SOFT, foreground=AQUA_DARK)
        self.tree.tag_configure("nowarn", background=CARD)

        hint = tk.Frame(self, bg=CARD)
        hint.pack(fill="x", padx=18)
        self.hint_lbl = label(hint, "", 9, False, AMBER)
        self.hint_lbl.pack(anchor="w")

        ttk.Button(foot, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(foot, text="导入选中", style="Accent.TButton",
                   command=self._do_import).pack(side="right", padx=(0, 8))
        ttk.Button(foot, text="全选", command=lambda: self._set_all(True)).pack(side="left")
        ttk.Button(foot, text="全不选", command=lambda: self._set_all(False)).pack(side="left", padx=(8, 0))

    @staticmethod
    def _same_slot(cand: Dict[str, Any], ev: Dict[str, Any], st) -> bool:
        if (ev.get("title") or "").strip() != (cand.get("title") or "").strip():
            return False
        ev_st = C.from_iso(ev.get("start")) if ev.get("start") else None
        if st and ev_st:
            return abs((ev_st - st).total_seconds()) <= 300
        # 没有开始时间时，用标题 + 地点兜底
        loc = (cand.get("location") or "").strip()
        return bool(loc) and loc == (ev.get("location") or "").strip()

    @staticmethod
    def _can_fill(cand: Dict[str, Any], ev: Dict[str, Any]) -> bool:
        """只有能证明是同一条日程时才把链接补到旧记录。"""
        org_a = (cand.get("organizer") or "").strip().lower()
        org_b = (ev.get("organizer") or "").strip().lower()
        if org_a and org_b and org_a == org_b:
            return True
        ref_a = (cand.get("source_ref") or "").strip()
        ref_b = (ev.get("source_ref") or "").strip()
        if ref_a and ref_b and ref_a == ref_b and ref_a not in ("粘贴文本", "手工"):
            return True
        loc = (cand.get("location") or "").strip()
        return bool(loc) and loc == (ev.get("location") or "").strip() and not org_a and not org_b

    def _mark_duplicates(self) -> None:
        existing = self.app.store.list_events(limit=5000)
        self.dups: Dict[int, bool] = {}
        self.dup_ids: Dict[int, int] = {}
        self.fill_link: Dict[int, bool] = {}
        fill_targets: Dict[int, int] = {}
        seen: List[Dict[str, Any]] = []
        for i, cand in enumerate(self.cands):
            dup = False
            st = C.from_iso(cand.get("start"))
            for e in existing:
                if not self._same_slot(cand, e, st):
                    continue
                dup = True
                self.dup_ids[i] = e["id"]
                prev = fill_targets.get(e["id"])
                link = C.event_link(cand)
                if prev is None and not C.event_link(e) and link and self._can_fill(cand, e):
                    self.fill_link[i] = True
                    self._checked[i] = True
                    fill_targets[e["id"]] = i
                elif prev is not None and link and not C.event_link(self.cands[prev]):
                    # 同一条旧记录只补一次，后面的候选把链接并给前一条
                    self.cands[prev]["link"] = link
                break
            if not dup:
                for s in seen:
                    if not self._same_slot(cand, s, st):
                        continue
                    dup = True
                    link = C.event_link(cand)
                    if link and not C.event_link(s):
                        s["link"] = link
                    break
            self.dups[i] = dup
            if dup and not self.fill_link.get(i):
                self._checked[i] = False
            seen.append(cand)

    def _refresh_rows(self) -> None:
        self.tree.delete(*self.tree.get_children())
        for i, cand in enumerate(self.cands):
            mark = "✓" if self._checked[i] else ""
            start = cand.get("start") or "未定"
            end = cand.get("end") or "—"
            place = cand.get("location") or "—"
            link = C.event_link(cand)
            if link:
                link = short_url(link)
            else:
                tgt = C.join_target(cand)
                link = (f"{tgt.get('platform')} {C.code_text(tgt['code'], tgt.get('key') or 'tencent')}"
                        + (f" · 密码 {tgt['pwd']}" if tgt.get("pwd") else "")
                        if tgt.get("code") else "—")
            src = {"ics": "日历", "eml": "邮件", "text": "文本", "manual": "手工"}.get(
                cand.get("source"), cand.get("source") or "")
            warns = cand.get("warnings") or []
            warn = next((w for w in warns if "时区" in w), warns[0] if warns else "")
            if self.fill_link.get(i):
                tags = ("fill",)
            elif self.dups.get(i):
                tags = ("dup",)
            else:
                tags = ("nowarn",)
            self.tree.insert("", "end", iid=str(i),
                             values=(mark, cand["title"], start, end, place, link, warn, src),
                             tags=tags)
        n_checked = sum(1 for v in self._checked.values() if v)
        hints = []
        if any(self.fill_link.values()):
            hints.append(f"{sum(1 for v in self.fill_link.values() if v)} 条蓝色行会把会议链接补到已有记录")
        if any(self.dups.values()):
            hints.append("橙色行为疑似重复（同名且时间相差 5 分钟内），默认不勾选；蓝色行除外")
        missing = sum(1 for c in self.cands if not c.get("start"))
        if missing:
            hints.append(f"{missing} 条未识别到时间，导入后请补时间")
        tz_names = sorted({n for i, c in enumerate(self.cands)
                           if self._checked.get(i) for n in (c.get("tz_unknown") or [])})
        if tz_names:
            hints.append(f"⚠ {len(tz_names)} 个时区未识别（{'、'.join(tz_names)}），"
                         f"已按本机时间，导入前会再确认")
        warns = [w for c in self.cands for w in (c.get("warnings") or [])]
        if warns:
            hints.append(f"{len(warns)} 条提示：{warns[0]}")
        self.hint_lbl.configure(text="；".join(hints) if hints else f"已勾选 {n_checked} 条")

    def _on_click(self, event) -> None:
        iid = self.tree.identify_row(event.y)
        col = self.tree.identify_column(event.x)
        if not iid:
            return
        idx = int(iid)
        if col == "#1":
            self._checked[idx] = not self._checked[idx]
            self._refresh_rows()
            self.tree.selection_set(iid)

    def _toggle_focus(self) -> None:
        sel = self.tree.selection()
        if sel:
            idx = int(sel[0])
            self._checked[idx] = not self._checked[idx]
            self._refresh_rows()
            self.tree.selection_set(sel[0])

    def _set_all(self, value: bool) -> None:
        for i in self._checked:
            self._checked[i] = value
        self._refresh_rows()

    def _do_import(self) -> None:
        bad_cands = [c for i, c in enumerate(self.cands)
                     if self._checked.get(i) and c.get("tz_unknown")]
        if bad_cands:
            names = "、".join(dict.fromkeys(n for c in bad_cands for n in c["tz_unknown"]))
            if not messagebox.askyesno(
                    APP_TITLE,
                    f"{len(bad_cands)} 条日程的时区未识别（{names}），时间已按本机计算，"
                    f"可能偏差数小时。仍要导入？\n\n导入后会在备注里标注，可再核对修改。",
                    parent=self):
                return
        ids: List[int] = []
        created: List[int] = []
        filled = 0
        filled_eids: set = set()
        try:
            with self.app.store.batch():
                for i, cand in enumerate(self.cands):
                    if not self._checked.get(i):
                        continue
                    eid = self.dup_ids.get(i)
                    if eid is not None and eid in filled_eids:
                        continue
                    if self.fill_link.get(i) and eid is not None:
                        old = self.app.store.get_event(eid)
                        if old and not C.event_link(old):
                            old["link"] = C.event_link(cand)
                            ids.append(self.app.store.save_event(old))
                            filled += 1
                            filled_eids.add(eid)
                            continue
                    ev = dict(cand)
                    ev.pop("warnings", None)
                    tz = ev.pop("tz_unknown", [])
                    if tz:
                        marker = ("[时区未识别] 原时区：" + "、".join(tz)
                                  + "，时间已按本机换算，请核对")
                        ev["note"] = ((ev.get("note") or "") + "\n" + marker).strip()
                    ev["status"] = "pending"
                    nid = self.app.store.save_event(ev)
                    created.append(nid)
                    ids.append(nid)
        except Exception as exc:
            messagebox.showerror(
                APP_TITLE, f"导入失败：{exc}；已回滚本次导入", parent=self)
            return
        self.destroy()
        if self.on_imported:
            self.on_imported(ids)
        parts = []
        if len(created):
            parts.append(f"已导入 {len(created)} 条")
        if filled:
            parts.append(f"补链接 {filled} 条")
        if parts:
            messagebox.showinfo(APP_TITLE, "，".join(parts) + "。", parent=self.app)


# ---------------------------------------------------------------------------
# 粘贴识别
# ---------------------------------------------------------------------------

class PasteDialog(tk.Toplevel):
    def __init__(self, app: App, on_parsed):
        super().__init__(app)
        self.app = app
        self.on_parsed = on_parsed
        self.title("粘贴会议通知")
        self.configure(bg=CARD)
        self.transient(app)
        self.grab_set()
        self.resizable(True, True)
        self._build()
        fit_dialog(self, app, pref_w=760, min_w=640, min_h=480)

    def _build(self) -> None:
        foot = tk.Frame(self, bg=CARD)
        foot.pack(side="bottom", fill="x", padx=18, pady=14)
        label(self, "把微信、飞书或邮件里的会议通知整段粘进来", 12, True).pack(
            anchor="w", padx=18, pady=(14, 2))
        label(self, "支持：2026年11月20日 14:00-15:30 / 明天下午3点 / 11月21日 09:00 等写法",
              9, False, SUB).pack(anchor="w", padx=18, pady=(0, 8))

        wrap = tk.Frame(self, bg=CARD, highlightbackground=LINE, highlightthickness=1)
        wrap.pack(fill="both", expand=True, padx=18)
        self.text = tk.Text(wrap, font=(UI_FONT, 10), wrap="word", bd=0, padx=10, pady=8,
                            highlightthickness=0)
        self.text.pack(fill="both", expand=True)
        self.text.focus_set()
        self.text.insert("1.0", "")

        ttk.Button(foot, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(foot, text="识别并预览", style="Accent.TButton",
                   command=self._parse).pack(side="right", padx=(0, 8))
        self.bind("<Escape>", lambda e: self.destroy())
        self.bind("<Control-Return>", lambda e: self._parse())

    def _parse(self) -> None:
        text = self.text.get("1.0", "end").strip()
        if not text:
            messagebox.showinfo(APP_TITLE, "先粘贴一段会议通知。", parent=self)
            return
        try:
            cands = C.parse_text(text, ref="粘贴文本")
        except ValueError as exc:
            messagebox.showwarning(APP_TITLE, str(exc), parent=self)
            return
        self.destroy()
        self.on_parsed(cands, source_desc="粘贴文本识别")


# ---------------------------------------------------------------------------
# 提醒弹窗
# ---------------------------------------------------------------------------

class ReminderPopup(tk.Toplevel):
    def __init__(self, app: App, due: Dict[str, Any]):
        super().__init__(app)
        self.app = app
        self.due = due
        self.eid = due["event_id"]
        self.merged: List[Dict[str, Any]] = []
        self.title("日程提醒")
        self.configure(bg=CARD)
        self.resizable(False, False)
        self.attributes("-topmost", True)
        self.protocol("WM_DELETE_WINDOW", self._ack)
        self._build()
        self._place_bottom_right()
        self.lift()

    def _place_bottom_right(self) -> None:
        self.update_idletasks()
        wx, wy, ww, wh = _work_area(self.app)
        w = min(max(self.winfo_reqwidth(), 460), ww - 48)
        h = min(max(self.winfo_reqheight(), 200), wh - 120)
        # 同时多条提醒时向上错开，避免叠在同一坐标
        idx = sum(1 for k, p in self.app.popups.items()
                  if k != self.eid and p.winfo_exists())
        x = wx + ww - w - 24
        y = wy + wh - h - 24 - idx * 110
        x = max(wx + 12, x)
        y = max(wy + 12, y)
        self.geometry(f"{w}x{h}+{x}+{y}")

    def _build(self) -> None:
        bar = tk.Frame(self, bg=ACCENT, height=4)
        bar.pack(fill="x")

        body = tk.Frame(self, bg=CARD)
        body.pack(fill="both", expand=True, padx=20, pady=(14, 10))

        btns = tk.Frame(body, bg=CARD)
        btns.pack(side="bottom", fill="x", pady=(8, 0))
        target = C.join_target(self.due)
        self._jm = C.join_modes(self.due)
        if target:
            jm = self._jm
            modes = available_modes(jm.get("modes") or [])
            primary = next((m for m in modes if m.get("primary")), None)
            text = primary_join_text(self.due, target, primary)
            row_join = tk.Frame(btns, bg=CARD)
            row_join.pack(fill="x", pady=(0, 6))
            ttk.Button(row_join, text=text, style="Accent.TButton",
                       command=self._join).pack(side="left", fill="x", expand=True)
            others = [m for m in modes if m is not primary]
            if others:
                mb = tk.Menubutton(row_join, text="其他方式 ▾", font=(UI_FONT, 9),
                                   relief="flat", bd=0, bg=CARD, fg=ACCENT,
                                   activebackground=ACCENT_SOFT, cursor="hand2",
                                   padx=8)
                menu = tk.Menu(mb, tearoff=0, font=(UI_FONT, 9))
                for m in others:
                    menu.add_command(label=m.get("label") or "",
                                     command=lambda mm=m: join(self, jm, mm))
                mb["menu"] = menu
                mb.pack(side="left", padx=(6, 0))

        head = tk.Frame(body, bg=CARD)
        head.pack(fill="x")
        label(head, _offset_text(self.due["offset"]), 9, True, ACCENT).pack(side="left")
        label(head, C.KIND_LABEL.get(self.due.get("kind"), ""), 9, False, SUB).pack(side="left", padx=(10, 0))

        tk.Label(body, text=self.due["title"], font=(UI_FONT, 13, "bold"), fg=TEXT, bg=CARD,
                 anchor="w", justify="left", wraplength=400).pack(fill="x", pady=(4, 6))

        info_lines = [C.fmt_range(self.due)]
        if self.due.get("location"):
            info_lines.append(self.due["location"])
        if self.due.get("organizer"):
            info_lines.append("召集人：" + self.due["organizer"])
        info = "  ·  ".join(info_lines)
        tk.Label(body, text=info, font=(UI_FONT, 10), fg=SUB, bg=CARD, anchor="w",
                 justify="left", wraplength=400).pack(fill="x")

        row_snooze = tk.Frame(btns, bg=CARD)
        row_snooze.pack(fill="x")
        ttk.Button(row_snooze, text="稍后 5 分钟",
                   command=lambda: self._snooze(5)).pack(side="left")
        ttk.Button(row_snooze, text="稍后 15 分钟",
                   command=lambda: self._snooze(15)).pack(side="left", padx=(6, 0))

        row_main = tk.Frame(btns, bg=CARD)
        row_main.pack(fill="x", pady=(6, 0))
        ttk.Button(row_main, text="知道了", command=self._ack).pack(side="right")
        ttk.Button(row_main, text="标记完成", style="Ghost.TButton",
                   command=self._done).pack(side="right", padx=(0, 6))

        # 同名日程在同一分钟到期的其它提醒，追加显示在这里
        self.extra = tk.Label(body, text="", font=(UI_FONT, 9), fg=SUB, bg=CARD,
                              anchor="w", justify="left", wraplength=400)
        self.extra.pack(fill="x", pady=(6, 0))

    def add_merged(self, due: Dict[str, Any]) -> None:
        """把同一分钟到期的同名提醒并入本窗口，而不是另开一个窗。"""
        self.merged.append(due)
        lines = [f"同一时间另有 {len(self.merged)} 条同名提醒："]
        for d in self.merged:
            lines.append(f"· {C.fmt_range(d)}（{_offset_text(d['offset'])}）")
        self.extra.configure(text="\n".join(lines))
        self._place_bottom_right()

    def _ack(self) -> None:
        self.app.popups.pop(self.eid, None)
        self.destroy()

    def _done(self) -> None:
        self.app.store.set_status(self.eid, "done")
        self.app.refresh()
        self._ack()

    def _snooze(self, minutes: int) -> None:
        self.app.store.snooze(self.eid, minutes)
        self.app._update_status()
        self._ack()

    def _join(self) -> None:
        """主按钮：按首选方式入会；没有首选方式时退回老的统一入口。"""
        jm = getattr(self, "_jm", None) or C.join_modes(self.due)
        modes = available_modes(jm.get("modes") or [])
        primary = next((m for m in modes if m.get("primary")), None)
        if primary:
            join(self, jm, primary)
            return
        target = C.join_target(self.due)
        if not target:
            messagebox.showinfo(APP_TITLE, "该日程没有可用的会议链接。", parent=self)
            return
        open_join(self, target)


class MissedPopup(tk.Toplevel):
    """程序没开着（关机/休眠/合盖）期间错过的提醒，汇总成一条提示。"""

    MAX_ROWS = 6

    def __init__(self, app: App, items: List[Dict[str, Any]]):
        super().__init__(app)
        self.app = app
        self.items = items
        self.title("错过的提醒")
        self.configure(bg=CARD)
        self.resizable(False, False)
        self.attributes("-topmost", True)
        self.protocol("WM_DELETE_WINDOW", self._close)
        self._build()
        self._place_bottom_right()

    def _build(self) -> None:
        bar = tk.Frame(self, bg=AMBER, height=4)
        bar.pack(fill="x")
        body = tk.Frame(self, bg=CARD)
        body.pack(fill="both", expand=True, padx=20, pady=(14, 12))

        tk.Label(body, text=f"有 {len(self.items)} 条提醒错过了", font=(UI_FONT, 13, "bold"),
                 fg=TEXT, bg=CARD, anchor="w").pack(fill="x")
        tk.Label(body, text="程序当时没在运行（关机、休眠或未启动），这些提醒已保留，"
                            "请核对是否还需要处理。",
                 font=(UI_FONT, 9), fg=SUB, bg=CARD, anchor="w", justify="left",
                 wraplength=430).pack(fill="x", pady=(4, 8))

        for item in self.items[: self.MAX_ROWS]:
            row = tk.Frame(body, bg=CARD)
            row.pack(fill="x", pady=2)
            when = (item.get("fire_at") or "")[5:16]
            tk.Label(row, text=when, font=(UI_FONT, 9), fg=SUB, bg=CARD, width=12,
                     anchor="w").pack(side="left")
            title = item.get("title") or "未命名"
            tk.Label(row, text=title if len(title) <= 24 else title[:23] + "…",
                     font=(UI_FONT, 9, "bold"), fg=TEXT, bg=CARD, anchor="w").pack(side="left")
            tk.Button(row, text="查看", font=(UI_FONT, 9), bd=0, relief="flat",
                      bg=ACCENT_SOFT, fg=ACCENT, padx=6, cursor="hand2",
                      command=lambda eid=item["event_id"]: self._open(eid)).pack(side="right")
        if len(self.items) > self.MAX_ROWS:
            tk.Label(body, text=f"另有 {len(self.items) - self.MAX_ROWS} 条未列出，可在列表里查看",
                     font=(UI_FONT, 8), fg=SUB, bg=CARD, anchor="w").pack(fill="x", pady=(4, 0))

        foot = tk.Frame(body, bg=CARD)
        foot.pack(fill="x", pady=(10, 0))
        ttk.Button(foot, text="知道了", style="Accent.TButton",
                   command=self._close).pack(side="right")

    def _place_bottom_right(self) -> None:
        self.update_idletasks()
        wx, wy, ww, wh = _work_area(self.app)
        w = min(max(self.winfo_reqwidth(), 480), ww - 48)
        h = min(self.winfo_reqheight(), wh - 120)
        self.geometry(f"{w}x{h}+{wx + ww - w - 24}+{wy + wh - h - 24}")

    def _open(self, eid: int) -> None:
        self.app._show_from_tray()
        self.app.set_filter("all")
        for iid, ev in self.app.row_map.items():
            if int(ev["id"]) == int(eid):
                self.app.tree.selection_set(iid)
                self.app.tree.see(iid)
                self.app._render_detail(ev)
                break
        self._close()

    def _close(self) -> None:
        if self.app.missed_popup is self:
            self.app.missed_popup = None
        self.destroy()


# ---------------------------------------------------------------------------
# 设置
# ---------------------------------------------------------------------------

class SettingsDialog(tk.Toplevel):
    def __init__(self, app: App):
        super().__init__(app)
        self.app = app
        self.title("设置")
        self.configure(bg=CARD)
        self.transient(app)
        self.grab_set()
        self.resizable(False, False)
        self._build()
        self._fit_canvas()
        fit_dialog(self, app, min_w=480, min_h=380)
        self.update_idletasks()

    def _fit_canvas(self) -> None:
        """按内容高度收缩画布：内容不满一屏时不留大片空白，超出时出现滚动条。"""
        self.update_idletasks()
        body_h = self._body.winfo_reqheight()
        if not body_h:
            return
        self._canvas.configure(height=min(body_h, 520))
        self.update_idletasks()
        self._canvas.configure(scrollregion=self._canvas.bbox("all"))

    def _build(self) -> None:
        # 底部按钮固定，内容区可上下滚动：节假日日历多了也不压缩内容
        foot = tk.Frame(self, bg=CARD)
        foot.pack(side="bottom", fill="x", padx=18, pady=(10, 14))
        ttk.Button(foot, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(foot, text="保存", style="Accent.TButton",
                   command=self._save).pack(side="right", padx=(0, 8))
        wrap = tk.Frame(self, bg=CARD)
        wrap.pack(side="top", fill="both", expand=True, padx=(12, 0), pady=(6, 0))
        self._canvas = tk.Canvas(wrap, bg=CARD, highlightthickness=0, bd=0,
                                 width=540, height=520)
        self._vbar = ttk.Scrollbar(wrap, orient="vertical", command=self._canvas.yview)
        self._canvas.configure(yscrollcommand=self._vbar.set)
        self._canvas.pack(side="left", fill="both", expand=True)
        self._vbar.pack(side="right", fill="y")
        body = tk.Frame(self._canvas, bg=CARD)
        self._body = body
        self._body_win = self._canvas.create_window((0, 0), window=body, anchor="nw")
        body.bind("<Configure>", lambda e: self._canvas.configure(
            scrollregion=self._canvas.bbox("all")))
        self._canvas.bind("<Configure>", lambda e: self._canvas.itemconfigure(
            self._body_win, width=e.width))

        def _wheel(e):
            if body.winfo_reqheight() > self._canvas.winfo_height():
                self._canvas.yview_scroll(int(-e.delta / 120), "units")

        self.bind("<MouseWheel>", _wheel)

        label(body, "默认提醒", 10, True).pack(anchor="w", padx=(6, 18), pady=(10, 4))
        wrap0 = tk.Frame(body, bg=CARD)
        wrap0.pack(anchor="w", padx=(6, 18))
        active = {int(x) for x in self.app.store.default_remind().split(",")
                  if x.strip().lstrip("-").isdigit()}
        self.vars: Dict[int, tk.BooleanVar] = {}
        for i, (name, minutes) in enumerate(C.REMIND_PRESETS):
            var = tk.BooleanVar(value=minutes in active)
            self.vars[minutes] = var
            ttk.Checkbutton(wrap0, text=name, variable=var).grid(
                row=i // 3, column=i % 3, sticky="w", padx=(0, 16), pady=2)

        tk.Frame(body, bg=LINE, height=1).pack(fill="x", padx=(6, 18), pady=12)
        self.sound_var = tk.BooleanVar(value=self.app.store.get_setting("sound", "1") == "1")
        self.sound_file_var = tk.StringVar(
            value=self.app.store.get_setting("sound_file", ""))
        snd_row = tk.Frame(body, bg=CARD)
        snd_row.pack(anchor="w", fill="x", padx=(6, 18))
        ttk.Checkbutton(snd_row, text="提醒时播放提示音",
                        variable=self.sound_var).pack(side="left")
        ttk.Button(snd_row, text="试听",
                   command=lambda: self.app._play_sound(self.sound_file_var.get())
                   ).pack(side="left", padx=(10, 0))
        ttk.Button(snd_row, text="选择铃声…", command=self._pick_sound).pack(
            side="left", padx=(8, 0))
        ttk.Button(snd_row, text="恢复默认", command=self._reset_sound).pack(
            side="left", padx=(8, 0))
        self.sound_label = label(body, self._sound_label_text(), 9, False, SUB)
        self.sound_label.pack(anchor="w", padx=(6, 18), pady=(2, 0))

        tk.Frame(body, bg=LINE, height=1).pack(fill="x", padx=(6, 18), pady=12)
        label(body, "数据位置", 10, True).pack(anchor="w", padx=(6, 18))
        label(body, self.app.store.path, 9, False, SUB).pack(
            anchor="w", padx=(6, 18), pady=(2, 6))
        row = tk.Frame(body, bg=CARD)
        row.pack(anchor="w", padx=(6, 18))
        ttk.Button(row, text="打开数据文件夹", command=self._open_dir).pack(side="left")
        ttk.Button(row, text="备份数据库", command=self._backup).pack(side="left", padx=(8, 0))

        tk.Frame(body, bg=LINE, height=1).pack(fill="x", padx=(6, 18), pady=12)
        label(body, "日历发布（本地 ICS 订阅）", 10, True).pack(anchor="w", padx=(6, 18))
        cfg = C.publish_config(self.app.store)
        self.publish_var = tk.BooleanVar(value=cfg["enabled"])
        ttk.Checkbutton(body, text="启用：生成本地订阅文件，供 Outlook“从 Internet 订阅”",
                        variable=self.publish_var).pack(anchor="w", padx=(6, 18), pady=(2, 4))

        path_row = tk.Frame(body, bg=CARD)
        path_row.pack(anchor="w", fill="x", padx=(6, 18))
        self.publish_path_var = tk.StringVar(value=cfg["path"])
        ttk.Entry(path_row, textvariable=self.publish_path_var, width=42).pack(
            side="left", fill="x", expand=True)
        ttk.Button(path_row, text="选择…", command=self._pick_publish_path).pack(
            side="left", padx=(6, 0))

        span_row = tk.Frame(body, bg=CARD)
        span_row.pack(anchor="w", padx=(6, 18), pady=(6, 0))
        label(span_row, "过去", 9, False, SUB).pack(side="left")
        self.publish_past_var = tk.StringVar(value=str(cfg["past_days"]))
        ttk.Spinbox(span_row, from_=0, to=365, width=5,
                    textvariable=self.publish_past_var).pack(side="left", padx=(4, 2))
        label(span_row, "天 · 未来", 9, False, SUB).pack(side="left")
        self.publish_future_var = tk.StringVar(value=str(cfg["future_days"]))
        ttk.Spinbox(span_row, from_=1, to=3650, width=6,
                    textvariable=self.publish_future_var).pack(side="left", padx=(4, 2))
        label(span_row, "天；只发布未完成日程，不含时间阻断", 9, False, SUB).pack(side="left")

        pub_row = tk.Frame(body, bg=CARD)
        pub_row.pack(anchor="w", padx=(6, 18), pady=(6, 2))
        ttk.Button(pub_row, text="立即发布", command=self._publish_now).pack(side="left")
        ttk.Button(pub_row, text="打开所在文件夹", command=self._open_publish_dir).pack(
            side="left", padx=(8, 0))
        self.publish_state = label(body, self._publish_state_text(), 9, False, SUB)
        self.publish_state.pack(anchor="w", padx=(6, 18), pady=(4, 0))

        tk.Frame(body, bg=LINE, height=1).pack(fill="x", padx=(6, 18), pady=12)
        label(body, "节假日安排（重复日程“跳过周末和节假日”用）", 10, True).pack(
            anchor="w", padx=(6, 18))
        label(body, "按国家/地区分别维护节假日表；每条重复日程可单独勾选适用哪些日历。",
              9, False, SUB).pack(anchor="w", padx=(6, 18), pady=(2, 2))
        self.holiday_box = tk.Frame(body, bg=CARD)
        self.holiday_box.pack(anchor="w", fill="x", padx=(6, 18))
        self.holiday_state: Dict[str, tk.Label] = {}
        self._rebuild_holiday_rows()

        tk.Frame(body, bg=LINE, height=1).pack(fill="x", padx=(6, 18), pady=12)
        label(body, f"{APP_TITLE} {VERSION} · {C.COPYRIGHT}", 9, False, SUB).pack(
            anchor="w", padx=(6, 18))
        label(body, "关闭主窗口后保留在托盘，提醒继续；从托盘“退出程序”才停止。", 9, False, AMBER).pack(
            anchor="w", padx=(6, 18), pady=(2, 0), )

    def _rebuild_holiday_rows(self) -> None:
        """按日历重建节假日区：平铺列出各国家/地区的节假日信息，不再分“中国/其他国家”两组。"""
        for w in self.holiday_box.winfo_children():
            w.destroy()
        self.holiday_state = {}
        cals = self.app.store.list_calendars()
        for cal in cals:
            self._build_calendar_row(self.holiday_box, cal)
        add_row = tk.Frame(self.holiday_box, bg=CARD)
        add_row.pack(anchor="w", pady=(6, 0))
        ttk.Button(add_row, text="新增国家/地区…",
                   command=self._add_calendar).pack(side="left")
        ttk.Button(add_row, text="模板…",
                   command=self._save_holiday_template).pack(side="left", padx=(8, 0))
        label(add_row, "按国家/地区单独建表；可先另存标准格式模板，填好后再导入",
              9, False, SUB).pack(side="left", padx=(8, 0))

    def _save_holiday_template(self) -> None:
        """把随程序附带的标准节假日表模板另存到指定位置，填好后再导入。"""
        src = holiday_template_path()
        if src is None:
            messagebox.showwarning(
                APP_TITLE,
                f"未找到模板文件 {HOLIDAY_TEMPLATE_NAME}，请确认它和程序放在同一目录。",
                parent=self)
            return
        path = filedialog.asksaveasfilename(
            parent=self, title="保存节假日表模板", defaultextension=".xlsx",
            initialfile=HOLIDAY_TEMPLATE_NAME, filetypes=[("Excel 工作簿", "*.xlsx")])
        if not path:
            return
        if not path.lower().endswith(".xlsx"):
            path += ".xlsx"
        try:
            if os.path.normcase(os.path.abspath(path)) != os.path.normcase(os.path.abspath(str(src))):
                shutil.copyfile(src, path)
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"保存模板失败：{exc}", parent=self)
            return
        messagebox.showinfo(
            APP_TITLE,
            f"模板已保存到：\n{path}\n\n按模板填好日期与类型（记得删除示例行），"
            f"再点对应日历的“导入…”即可。", parent=self)

    def _build_calendar_row(self, parent: tk.Misc, cal: Dict[str, Any]) -> None:
        row = tk.Frame(parent, bg=CARD)
        row.pack(fill="x", anchor="w", pady=2)
        tk.Label(row, text=cal["name"], font=(UI_FONT, 9, "bold"), fg=TEXT, bg=CARD,
                 width=10, anchor="w").pack(side="left")
        summ = cal.get("summary") or {}
        if summ.get("total"):
            txt = f"{'、'.join(summ['years'])} 年 · 放假 {summ['off']} 天"
            if summ.get("work"):
                txt += f"，调休上班 {summ['work']} 天"
        else:
            txt = "未导入"
        st = label(row, txt, 9, False, SUB if summ.get("total") else AMBER)
        st.pack(side="left", padx=(6, 10))
        self.holiday_state[cal["id"]] = st
        ttk.Button(row, text="清空", width=5,
                   command=lambda c=cal: self._clear_holidays(c)).pack(side="right")
        ttk.Button(row, text="查看", width=5,
                   command=lambda c=cal: self._show_holidays(c)).pack(side="right", padx=(0, 4))
        ttk.Button(row, text="导入…", width=6,
                   command=lambda c=cal: self._import_holidays(c)).pack(side="right", padx=(0, 4))
        if cal.get("category") != C.HOLIDAY_CAT_CN:
            ttk.Button(row, text="删除", width=5,
                       command=lambda c=cal: self._delete_calendar(c)).pack(
                side="right", padx=(0, 4))

    def _add_calendar(self) -> None:
        name = simpledialog.askstring(
            "新增国家/地区节假日", "名称（如：沙特、阿尔及利亚）：", parent=self)
        if name is None:
            return
        try:
            self.app.store.add_calendar(name, C.HOLIDAY_CAT_OTHER)
        except ValueError as exc:
            messagebox.showwarning(APP_TITLE, str(exc), parent=self)
            return
        self._rebuild_holiday_rows()
        self._fit_canvas()
        fit_dialog(self, self.app, min_w=480, min_h=380)

    def _delete_calendar(self, cal: Dict[str, Any]) -> None:
        total = (cal.get("summary") or {}).get("total", 0)
        extra = f"及其 {total} 天节假日记录" if total else ""
        if not messagebox.askyesno(
                APP_TITLE, f"删除日历“{cal['name']}”{extra}？\n"
                f"已建的重复日程不受影响，只是不再跳过这个日历的日期。", parent=self):
            return
        self.app.store.delete_calendar(cal["id"])
        self._rebuild_holiday_rows()
        self._fit_canvas()
        fit_dialog(self, self.app, min_w=480, min_h=380)

    def _import_holidays(self, cal: Dict[str, Any]) -> None:
        path = filedialog.askopenfilename(
            parent=self, title=f"选择“{cal['name']}”节假日安排表",
            filetypes=[("节假日安排表", "*.xlsx *.csv *.txt *.tsv *.ics *.docx"),
                       ("Excel 工作簿", "*.xlsx"), ("CSV / 文本", "*.csv *.txt *.tsv"),
                       ("日历文件", "*.ics"), ("Word 文档", "*.docx"), ("所有文件", "*.*")])
        if not path:
            return
        try:
            entries = C.parse_holiday_file(path)
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"读取节假日表失败：{exc}", parent=self)
            return
        years = sorted({e["day"][:4] for e in entries})
        work = len([e for e in entries if e["kind"] == C.HOLIDAY_WORK])
        off = len(entries) - work
        msg = (f"将导入到“{cal['name']}”日历，识别到 {len(entries)} 天（{'、'.join(years)} 年）："
               f"放假 {off} 天，调休上班 {work} 天。\n"
               f"导入将按年份整年覆盖该日历的现有记录（{os.path.basename(path)}）。继续？")
        if not messagebox.askyesno(APP_TITLE, msg, parent=self):
            return
        try:
            res = self.app.store.replace_holiday_years(entries, calendar_id=cal["id"])
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"保存节假日表失败：{exc}", parent=self)
            return
        self.app.store.set_calendar_source(cal["id"], os.path.basename(path))
        self._rebuild_holiday_rows()
        messagebox.showinfo(
            APP_TITLE, f"已向“{cal['name']}”导入 {res['total']} 天节假日安排。", parent=self)

    def _show_holidays(self, cal: Dict[str, Any]) -> None:
        rows = self.app.store.list_holidays(cal["id"])
        if not rows:
            messagebox.showinfo(APP_TITLE, f"“{cal['name']}”尚未导入节假日表。", parent=self)
            return
        HolidayDetailDialog(self, rows, calendar_name=cal["name"],
                            source=cal.get("source") or "",
                            updated=cal.get("updated") or "")

    def _clear_holidays(self, cal: Dict[str, Any]) -> None:
        s = cal.get("summary") or self.app.store.holiday_summary(cal["id"])
        if not s["total"]:
            return
        if not messagebox.askyesno(
                APP_TITLE, f"将清空“{cal['name']}”已导入的 {s['total']} 天节假日安排"
                f"（不影响已生成的日程）。继续？", parent=self):
            return
        self.app.store.clear_holidays(cal["id"])
        self._rebuild_holiday_rows()

    def _sound_label_text(self) -> str:
        p = self.sound_file_var.get().strip()
        return "当前铃声：" + (Path(p).name if p else "Day lily（内置）")

    def _pick_sound(self) -> None:
        path = filedialog.askopenfilename(
            parent=self, title="选择提示音",
            filetypes=[("音频文件", "*.wav *.mp3"), ("WAV", "*.wav"),
                       ("MP3", "*.mp3")])
        if not path:
            return
        if C.is_network_path(path):
            messagebox.showwarning(
                "不支持网络路径", "请先把铃声复制到本机磁盘，再选择本地文件。", parent=self)
            return
        src = Path(path)
        if src.suffix.lower() not in SOUND_SUFFIXES:
            messagebox.showwarning("格式不支持", "提示音只支持 WAV 或 MP3。", parent=self)
            return
        try:
            size = src.stat().st_size
        except OSError as exc:
            messagebox.showwarning("无法读取铃声", str(exc), parent=self)
            return
        if size > MAX_SOUND_BYTES:
            messagebox.showwarning(
                "铃声过大", "提示音不能超过 20 MB，请换一个更小的文件。", parent=self)
            return
        self.sound_file_var.set(path)
        self.sound_label.configure(text=self._sound_label_text())
        self.app._play_sound(path)

    def _reset_sound(self) -> None:
        self.sound_file_var.set("")
        self.sound_label.configure(text=self._sound_label_text())
        self.app._play_sound("")

    def _persist_sound(self, custom: str) -> str:
        """把选中的铃声复制到数据目录，原文件移动/删除不影响。"""
        if not custom:
            return ""
        if C.is_network_path(custom):
            return ""
        src = Path(custom).expanduser()
        if not src.is_file() or src.suffix.lower() not in SOUND_SUFFIXES:
            return ""
        try:
            if src.stat().st_size > MAX_SOUND_BYTES:
                return ""
        except OSError:
            return ""
        try:
            folder = Path(C.data_dir()) / "ringtones"
            folder.mkdir(parents=True, exist_ok=True)
            suffix = src.suffix.lower()
            dest = folder / ("自定义" + suffix)
            if src.resolve() != dest.resolve():
                shutil.copy2(src, dest)
            return str(dest)
        except Exception:
            return str(src)

    def _open_dir(self) -> None:
        try:
            os.startfile(C.data_dir())
        except Exception as exc:
            messagebox.showerror(APP_TITLE, str(exc), parent=self)

    def _backup(self) -> None:
        path = filedialog.asksaveasfilename(
            parent=self, title="备份数据库", defaultextension=".db",
            initialfile=f"schedule_backup_{datetime.now():%Y%m%d_%H%M}.db",
            filetypes=[("SQLite 数据库", "*.db")])
        if not path:
            return
        if C.is_network_path(path):
            if not messagebox.askyesno(
                    "备份到网络共享？",
                    "这是网络路径，数据库会写到远端共享。确认继续？", parent=self):
                return
        try:
            self.app.store.backup_to(path)
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"备份失败：{exc}", parent=self)
            return
        messagebox.showinfo(APP_TITLE, "备份完成。", parent=self)

    def _publish_state_text(self) -> str:
        stamp = self.app.store.get_setting("publish_last", "")
        count = self.app.store.get_setting("publish_last_count", "")
        err = self.app.store.get_setting("publish_last_error", "")
        if err:
            return "上次发布失败：" + err[:60]
        if stamp:
            return f"上次发布：{stamp} · {count or 0} 条"
        return "尚未发布"

    def _pick_publish_path(self) -> None:
        path = filedialog.asksaveasfilename(
            parent=self, title="选择订阅文件位置", defaultextension=".ics",
            initialfile=os.path.basename(self.publish_path_var.get()) or C.PUBLISH_FILE_NAME,
            filetypes=[("日历文件", "*.ics")])
        if path:
            self.publish_path_var.set(path)

    def _open_publish_dir(self) -> None:
        folder = os.path.dirname(os.path.abspath(self.publish_path_var.get()))
        try:
            os.makedirs(folder, exist_ok=True)
            os.startfile(folder)
        except Exception as exc:
            messagebox.showerror(APP_TITLE, str(exc), parent=self)

    def _apply_publish_settings(self) -> None:
        self.app.store.set_setting("publish_enabled", "1" if self.publish_var.get() else "0")
        self.app.store.set_setting("publish_path", self.publish_path_var.get().strip())
        self.app.store.set_setting("publish_past_days", str(max(0, int(
            self.publish_past_var.get() or 0))))
        self.app.store.set_setting("publish_future_days", str(max(1, int(
            self.publish_future_var.get() or 1))))

    def _publish_now(self) -> None:
        if C.is_network_path(self.publish_path_var.get()):
            messagebox.showwarning(
                "发布路径不支持网络共享", "请改选本机目录；需要共享时先映射成本地盘符。",
                parent=self)
            return
        try:
            self._apply_publish_settings()
        except (TypeError, ValueError):
            messagebox.showwarning(APP_TITLE, "天数需填数字。", parent=self)
            return
        info = self.app.publish_now()
        if info:
            self.publish_state.configure(text=self._publish_state_text())

    def _save(self) -> None:
        if self.publish_var.get() and C.is_network_path(self.publish_path_var.get()):
            messagebox.showwarning(
                "发布路径不支持网络共享", "请改选本机目录；需要共享时先映射成本地盘符。",
                parent=self)
            return
        try:
            # 先把发布天数校验完，再落任何设置，避免中途失败只保存一半
            max(0, min(3650, int(self.publish_past_var.get() or 0)))
            max(1, min(3650, int(self.publish_future_var.get() or 1)))
        except (TypeError, ValueError):
            messagebox.showwarning(APP_TITLE, "天数需填数字。", parent=self)
            return
        remind = ",".join(str(m) for m, v in sorted(self.vars.items()) if v.get())
        self.app.store.set_setting("default_remind", remind)
        self.app.store.set_setting("sound", "1" if self.sound_var.get() else "0")
        custom = self.sound_file_var.get().strip()
        if custom and not Path(custom).is_file():
            messagebox.showwarning(APP_TITLE, "所选铃声文件不存在，已恢复为内置 Day lily。",
                                   parent=self)
            custom = ""
            self.sound_file_var.set("")
            self.sound_label.configure(text=self._sound_label_text())
        saved_sound = self._persist_sound(custom)
        if custom and not saved_sound:
            messagebox.showwarning(
                "铃声无法导入", "只支持 20 MB 以内的 WAV/MP3，已恢复为内置 Day lily。",
                parent=self)
            self.sound_file_var.set("")
            self.sound_label.configure(text=self._sound_label_text())
        self.app.store.set_setting("sound_file", saved_sound)
        try:
            self._apply_publish_settings()
        except (TypeError, ValueError):
            messagebox.showwarning(APP_TITLE, "天数需填数字。", parent=self)
            return
        self.app._publish_sig = None
        self.app._publish_checked = datetime.min
        if self.publish_var.get():
            self.app.auto_publish()
        self.destroy()


class HolidayDetailDialog(tk.Toplevel):
    """已导入节假日安排明细（只读）。"""

    def __init__(self, app: App, rows: List[Dict[str, Any]], calendar_name: str = "",
                 source: Optional[str] = None, updated: Optional[str] = None):
        super().__init__(app)
        self.app = app
        self.title("节假日安排明细" + (f" · {calendar_name}" if calendar_name else ""))
        self.configure(bg=CARD)
        self.transient(app)
        self.resizable(True, True)
        top = tk.Frame(self, bg=CARD)
        top.pack(fill="x", padx=18, pady=(14, 6))
        years = sorted({r["day"][:4] for r in rows if r.get("day")})
        head_txt = (f"共 {len(rows)} 天（{'、'.join(years)} 年）" if years else "暂无记录")
        if calendar_name:
            head_txt = f"【{calendar_name}】" + head_txt
        label(top, head_txt, 11, True).pack(anchor="w")
        if source is None:
            src = app.store.get_setting("holiday_source", "")
            at = app.store.get_setting("holiday_import_at", "")
        else:
            src, at = source, updated or ""
        if src:
            label(top, f"来源：{src}" + (f" · {at}" if at else ""), 9, False, SUB).pack(
                anchor="w", pady=(2, 0))
        wrap = tk.Frame(self, bg=CARD)
        wrap.pack(fill="both", expand=True, padx=18, pady=(0, 8))
        txt = tk.Text(wrap, width=46, height=16, font=(UI_FONT, 10), wrap="none",
                      relief="solid", bd=1, highlightthickness=0)
        bar = ttk.Scrollbar(wrap, orient="vertical", command=txt.yview)
        txt.configure(yscrollcommand=bar.set)
        txt.pack(side="left", fill="both", expand=True)
        bar.pack(side="right", fill="y")
        wd_cn = "一二三四五六日"
        for r in rows:
            try:
                wd = "周" + wd_cn[date.fromisoformat(r["day"]).weekday()]
            except ValueError:
                wd = ""
            kind = C.HOLIDAY_KIND_LABEL.get(r.get("kind") or "", "放假")
            line = f"{r['day']}  {wd}  {kind}" + (f"  {r.get('name') or ''}" if r.get("name") else "")
            txt.insert("end", line + "\n")
        txt.configure(state="disabled")
        foot = tk.Frame(self, bg=CARD)
        foot.pack(fill="x", padx=18, pady=(0, 14))
        ttk.Button(foot, text="关闭", command=self.destroy).pack(side="right")
        self.bind("<Escape>", lambda e: self.destroy())
        fit_dialog(self, app, pref_w=520, pref_h=460, min_w=420, min_h=300)


# ---------------------------------------------------------------------------
# 入口
# ---------------------------------------------------------------------------

def _ensure_single_instance() -> bool:
    """命名互斥体：同一台机器只允许开一个实例。"""
    try:
        handle = ctypes.windll.kernel32.CreateMutexW(None, False,
                                                      "Local\\Timely_SingleInstance")
        if ctypes.windll.kernel32.GetLastError() == 183:  # ERROR_ALREADY_EXISTS
            return False
        globals()["_MUTEX_HANDLE"] = handle
        return True
    except Exception:
        return True


def _setup_logging() -> str:
    """窗口程序没有控制台，异常统一落盘到数据目录下的 app.log。"""
    log_dir = os.path.dirname(C.db_path())
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, "app.log")
    root = logging.getLogger()
    root.setLevel(logging.INFO)
    if not any(isinstance(h, logging.handlers.RotatingFileHandler) for h in root.handlers):
        handler = logging.handlers.RotatingFileHandler(
            log_path, maxBytes=1_000_000, backupCount=3, encoding="utf-8")
        handler.setFormatter(logging.Formatter(
            "%(asctime)s %(levelname)s %(name)s: %(message)s"))
        root.addHandler(handler)
    return log_path


def _report_callback_exception(self, exc, val, tb) -> None:
    logging.error("UI callback failed", exc_info=(exc, val, tb))


def main() -> None:
    log_path = _setup_logging()
    sys.excepthook = lambda t, v, tb: logging.error(
        "unhandled exception", exc_info=(t, v, tb))
    tk.Tk.report_callback_exception = _report_callback_exception
    if not _ensure_single_instance():
        root = tk.Tk()
        root.withdraw()
        messagebox.showinfo(APP_TITLE, "Timely 已经在运行。")
        return
    try:
        app = App()
        app.mainloop()
    except Exception as exc:
        logging.exception("startup failed")
        try:
            messagebox.showerror(APP_TITLE, f"启动失败：{exc}\n日志：{log_path}")
        except Exception:
            pass


if __name__ == "__main__":
    main()


