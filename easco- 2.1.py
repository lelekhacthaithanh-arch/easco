import bisect
from decimal import Decimal, InvalidOperation, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_UP, getcontext
import json
import math as _pymath
import os as _os
import platform
import re
import re as _re
import subprocess
import sys
import time as _pytime
import tkinter as tk
from tkinter import filedialog, messagebox, scrolledtext, simpledialog, ttk

try:
    import winsound as _winsound
except ImportError:
    _winsound = None

getcontext().prec = 28


class _EascoAbort(Exception):
    def __init__(self, msg, line=1, is_tle=False):
        super().__init__(msg)
        self.msg = msg
        self.line = line
        self.is_tle = is_tle


class _EascoText(str):
    def del_(self, target):
        return _EascoText(str(self).replace(str(target), ""))

    def add(self, suffix):
        return _EascoText(str(self) + str(suffix))


class _EascoArray(list):
    def add(self, item):
        self.append(item)
        return self

    def del_(self, target):
        if isinstance(target, Decimal):
            if target != target.to_integral_value():
                raise _EascoAbort("Chỉ mục mảng phải là số nguyên")
            idx = int(target)
            if -len(self) <= idx < len(self):
                self.pop(idx)
            return self
        if isinstance(target, int):
            if -len(self) <= target < len(self):
                self.pop(target)
            return self
        self[:] = [x for x in self if str(x) != str(target) and x != target]
        return self

    def _norm(self, idx):
        if isinstance(idx, slice):
            s = int(_to_dec(idx.start)) if idx.start is not None else None
            e = int(_to_dec(idx.stop)) if idx.stop is not None else None
            st = int(_to_dec(idx.step)) if idx.step is not None else None
            return slice(s, e, st)
        if isinstance(idx, Decimal):
            if idx != idx.to_integral_value():
                raise _EascoAbort("Chỉ mục mảng phải là số nguyên")
            return int(idx)
        if isinstance(idx, int):
            return idx
        raise _EascoAbort("Chỉ mục mảng không hợp lệ")

    def __getitem__(self, idx):
        return super().__getitem__(self._norm(idx))

    def __setitem__(self, idx, val):
        return super().__setitem__(self._norm(idx), val)

    def __str__(self):
        return ", ".join(_fmt_val(x) for x in self)


def _to_dec(val, line=1):
    if isinstance(val, Decimal):
        return val
    if isinstance(val, bool):
        return Decimal(int(val))
    if isinstance(val, int):
        return Decimal(val)
    if isinstance(val, float):
        if val != val or val in (float("inf"), float("-inf")):
            raise _EascoAbort(f"Số thực không hợp lệ '{val}'", line=line)
        return Decimal(str(val))
    try:
        return Decimal(str(val).strip())
    except InvalidOperation:
        raise _EascoAbort(f"Không chuyển được '{val}' thành số", line=line)


def to_decimal(val, line=1):
    return _to_dec(val, line=line)


def _fmt_val(val):
    if isinstance(val, _EascoArray):
        return ", ".join(_fmt_val(x) for x in val)
    if isinstance(val, (list, tuple)):
        return ", ".join(_fmt_val(x) for x in val)
    if isinstance(val, Decimal):
        if not val.is_finite():
            return str(val)
        if val == 0:
            return "0"
        q = +val
        txt = format(q, "f")
        if "." in txt:
            txt = txt.rstrip("0").rstrip(".")
        return txt if txt != "-0" else "0"
    if isinstance(val, float):
        return str(int(val)) if val.is_integer() else repr(val)
    return str(val)


def _e_round(val, step=1, mode=None, line=1):
    d_step = _to_dec(step, line=line)
    if d_step == 0:
        raise _EascoAbort("Bước làm tròn không được bằng 0", line=line)
    d_abs = abs(d_step)
    if mode is not None:
        m = str(mode).strip().lower()
        if m not in ("up", "down"):
            raise _EascoAbort(f"Chế độ làm tròn phải là 'up' hoặc 'down', nhận '{mode}'", line=line)
        rule = ROUND_CEILING if m == "up" else ROUND_FLOOR
        if isinstance(val, float):
            f_step = float(d_abs)
            u = _pymath.ceil(val / f_step) if m == "up" else _pymath.floor(val / f_step)
            return float(u * f_step)
        x = _to_dec(val, line=line)
        return (x / d_abs).to_integral_value(rounding=rule) * d_abs
    if isinstance(val, float):
        f_step = float(d_abs)
        q = val / f_step
        u = _pymath.floor(q + 0.5) if q >= 0 else _pymath.ceil(q - 0.5)
        return float(u * f_step)
    x = _to_dec(val, line=line)
    u = (x / d_abs).to_integral_value(rounding=ROUND_HALF_UP)
    res = u * d_abs
    return res.quantize(d_abs) if d_abs < 1 else res


def _flat_items(args, line=1):
    out = []
    for a in args:
        if isinstance(a, (_EascoArray, list, tuple)):
            out.extend(a)
        else:
            out.append(a)
    if not out:
        raise _EascoAbort("Danh sách rỗng", line=line)
    return out


class _E_RootIdx:
    def __init__(self, get_ln):
        self._get_ln = get_ln

    def __getitem__(self, deg):
        ln = self._get_ln()
        d = _to_dec(deg, line=ln)
        if d == 0:
            raise _EascoAbort("Bậc căn không được bằng 0", line=ln)

        def _calc(val):
            cur = self._get_ln()
            v = _to_dec(val, line=cur)
            if v < 0:
                if d == d.to_integral_value() and int(d) % 2 == 1:
                    return -((-v) ** (Decimal(1) / d))
                raise _EascoAbort(f"Không khai căn bậc chẵn/thập phân của số âm '{v}'", line=cur)
            if v == 0:
                return Decimal(0)
            if d == d.to_integral_value() and d > 0:
                n_int = int(d)
                x = Decimal(str(float(v) ** (1.0 / n_int))) if v > 0 else Decimal(1)
                if x == 0:
                    x = Decimal(1)
                n_dec = Decimal(n_int)
                nm1 = Decimal(n_int - 1)
                for _ in range(max(40, getcontext().prec + 15)):
                    xn = (nm1 * x + v / (x ** (n_int - 1))) / n_dec
                    if xn == x:
                        break
                    x = xn
                return +x
            return +(v ** (Decimal(1) / d))

        return _calc


class _E_Math:
    def __init__(self, get_ln):
        self._get_ln = get_ln
        self.pi = Decimal("3.14159265358979323846264338327950288419716939937510")
        self.e = Decimal("2.71828182845904523536028747135266249775724709369995")
        self.root = _E_RootIdx(get_ln)

    def squareroot(self, x):
        ln = self._get_ln()
        d = _to_dec(x, line=ln)
        if d < 0:
            raise _EascoAbort(f"Không lấy căn bậc 2 của số âm '{d}'", line=ln)
        return +d.sqrt()

    def power(self, base, exp):
        ln = self._get_ln()
        b = _to_dec(base, line=ln)
        e = _to_dec(exp, line=ln)
        return +(b ** int(e)) if e == e.to_integral_value() else +(b ** e)

    def abs(self, x):
        return abs(_to_dec(x, line=self._get_ln()))

    def floor(self, x):
        return _to_dec(x, line=self._get_ln()).to_integral_value(rounding=ROUND_FLOOR)

    def ceil(self, x):
        return _to_dec(x, line=self._get_ln()).to_integral_value(rounding=ROUND_CEILING)

    def sin(self, x):
        return _to_dec(_pymath.sin(float(_to_dec(x, line=self._get_ln()))), line=self._get_ln())

    def cos(self, x):
        return _to_dec(_pymath.cos(float(_to_dec(x, line=self._get_ln()))), line=self._get_ln())

    def tan(self, x):
        return _to_dec(_pymath.tan(float(_to_dec(x, line=self._get_ln()))), line=self._get_ln())

    def log(self, x, base=None):
        ln = self._get_ln()
        d = _to_dec(x, line=ln)
        if d <= 0:
            raise _EascoAbort("Giá trị log phải > 0", line=ln)
        if base is None:
            return +d.ln()
        return +(_to_dec(_pymath.log(float(d), float(_to_dec(base, line=ln))), line=ln))


class _E_Canvas:
    def __init__(self, c_widget, get_ln):
        self._c = c_widget
        self._get_ln = get_ln
        self._rt = None

    def clear(self):
        self._c.delete("all")

    def rect(self, x1, y1, x2, y2, fill="#333333", outline=""):
        ln = self._get_ln()
        coords = [float(_to_dec(v, line=ln)) for v in (x1, y1, x2, y2)]
        return self._c.create_rectangle(*coords, fill=str(fill), outline=str(outline) or str(fill))

    def oval(self, x1, y1, x2, y2, fill="#ff4444", outline=""):
        ln = self._get_ln()
        coords = [float(_to_dec(v, line=ln)) for v in (x1, y1, x2, y2)]
        return self._c.create_oval(*coords, fill=str(fill), outline=str(outline) or str(fill))

    def label(self, x, y, content="", fill="#ffffff", size=12):
        ln = self._get_ln()
        px = float(_to_dec(x, line=ln))
        py = float(_to_dec(y, line=ln))
        sz = int(_to_dec(size, line=ln))
        return self._c.create_text(px, py, text=str(content), fill=str(fill), font=("Arial", sz, "bold"))

    def after(self, ms, callback):
        delay = max(1, int(_to_dec(ms, line=self._get_ln())))

        def _run_cb():
            if not callable(callback):
                return
            if self._rt is not None:
                self._rt._start_t = _pytime.perf_counter()
            try:
                callback()
            except _EascoAbort as ab:
                if self._rt is not None:
                    if self._rt._is_skipped(ab):
                        return
                    self._rt.out_cb(f"[!] Dòng {ab.line}: {ab.msg}")
                else:
                    raise

        return self._c.after(delay, _run_cb)


class _E_Window:
    def __init__(self, tk_host, get_ln, ctrl=None):
        self._win = tk_host
        self._get_ln = get_ln
        self._ctrl = ctrl

    def text(self, content="", size=12):
        sz = int(_to_dec(size, line=self._get_ln()))
        lbl = tk.Label(self._win, text=str(content), font=("Arial", sz))
        lbl.pack(pady=6)
        return lbl

    def button(self, label="OK", action=None):
        btn = tk.Button(self._win, text=str(label), command=lambda: action() if callable(action) else None)
        btn.pack(pady=6)
        return btn

    def canvas(self, width=360, height=520, bg="#222222"):
        ln = self._get_ln()
        w = int(_to_dec(width, line=ln))
        h = int(_to_dec(height, line=ln))
        c = tk.Canvas(self._win, width=w, height=h, bg=str(bg), highlightthickness=0)
        c.pack(pady=4)
        return _E_Canvas(c, self._get_ln)

    def on_key(self, key_name, action):
        k = str(key_name).strip()
        m = {"left": "<Left>", "right": "<Right>", "up": "<Up>", "down": "<Down>", "space": "<space>"}
        seq = m.get(k.lower(), k if k.startswith("<") else f"<Key-{k}>")
        self._win.bind(seq, lambda e: action() if callable(action) else None)
        self._win.focus_set()

    def close(self):
        self._win.destroy()


class _EmbeddedGuiLib:
    def __init__(self, get_ln, stage_frame, on_gui_created, ctrl=None):
        self._get_ln = get_ln
        self._stage = stage_frame
        self._on_created = on_gui_created
        self._ctrl = ctrl
        self._windows = []
        self._canvases = []
        self._host_box = None

    def _ensure_host(self, title="Easco- 2.1 GUI"):
        if self._stage is None:
            return None
        if self._host_box is None or not self._host_box.winfo_exists():
            for ch in self._stage.winfo_children():
                ch.destroy()
            hdr = tk.Frame(self._stage, bg="#1e2430", padx=8, pady=5)
            hdr.pack(fill=tk.X)
            tk.Label(hdr, text=str(title), bg="#1e2430", fg="#e2e8f0", font=("Segoe UI", 9, "bold"), anchor="w").pack(side=tk.LEFT)
            body = tk.Frame(self._stage, bg="#11141a")
            body.pack(fill=tk.BOTH, expand=True)
            self._host_box = body
            if callable(self._on_created):
                self._on_created()
        return self._host_box

    def alert(self, title="Easco- 2.1", message=""):
        messagebox.showinfo(str(title), str(message))

    def warning(self, title="Warning", message=""):
        messagebox.showwarning(str(title), str(message))

    def error(self, title="Error", message=""):
        messagebox.showerror(str(title), str(message))

    def confirm(self, title="Confirm", message=""):
        return bool(messagebox.askyesno(str(title), str(message)))

    def prompt(self, title="Input", message="Enter value:"):
        res = simpledialog.askstring(str(title), str(message))
        return _EascoText(res) if res is not None else _EascoText("")

    def window(self, title="Easco- 2.1 Window", width=360, height=440):
        host = self._ensure_host(title=title)
        if host is not None and self._ctrl is not None:
            self._ctrl.attach_window(self._stage.winfo_toplevel())
        w_obj = _E_Window(host, self._get_ln, self._ctrl)
        self._windows.append(w_obj)
        return w_obj

    def canvas(self, width=340, height=400, bg="#181b22", title="Easco- 2.1 Canvas"):
        ln = self._get_ln()
        w = int(_to_dec(width, line=ln))
        h = int(_to_dec(height, line=ln))
        host = self._ensure_host(title=title)
        if host is None:
            return None
        if self._ctrl is not None:
            self._ctrl.attach_window(self._stage.winfo_toplevel())
        c = tk.Canvas(host, width=w, height=h, bg=str(bg), highlightthickness=1, highlightbackground="#334155")
        c.pack(pady=8)
        wrapper = _E_Canvas(c, self._get_ln)
        self._canvases.append(wrapper)
        return wrapper


class _E_Os:
    def cwd(self):
        return _EascoText(_os.getcwd())

    def list(self, path="."):
        return _EascoArray(_EascoText(n) for n in _os.listdir(str(path)))

    def exists(self, path):
        return _os.path.exists(str(path))

    def mkdir(self, path):
        _os.makedirs(str(path), exist_ok=True)
        return True

    def name(self):
        return _EascoText(platform.system())

    def env(self, key, default=""):
        return _EascoText(_os.environ.get(str(key), str(default)))


class _E_Sound:
    def __init__(self, get_ln):
        self._get_ln = get_ln

    def beep(self, freq=800, duration=300, times=1):
        ln = self._get_ln()
        f = max(37, min(32767, int(_to_dec(freq, line=ln))))
        dur = max(1, int(_to_dec(duration, line=ln)))
        cnt = max(1, int(_to_dec(times, line=ln)))
        for idx in range(cnt):
            if _winsound is not None:
                _winsound.Beep(f, dur)
            else:
                sys.stdout.write("\a")
                sys.stdout.flush()
                _pytime.sleep(dur / 1000.0)
            if idx + 1 < cnt:
                _pytime.sleep(0.05)

    def play(self, file_path):
        ln = self._get_ln()
        p = str(file_path)
        if not _os.path.exists(p):
            raise _EascoAbort(f"Không tìm thấy tệp âm thanh '{p}'", line=ln)
        if _winsound is not None and p.lower().endswith(".wav"):
            _winsound.PlaySound(p, _winsound.SND_FILENAME | _winsound.SND_ASYNC)
            return True
        if sys.platform.startswith("win"):
            _os.startfile(p)
        elif sys.platform == "darwin":
            subprocess.Popen(["afplay", p])
        else:
            subprocess.Popen(["xdg-open", p])
        return True

    def stop(self):
        if _winsound is not None:
            _winsound.PlaySound(None, _winsound.SND_PURGE)

    def note(self, note_name, duration=300):
        hz = {
            "C4": 262, "D4": 294, "E4": 330, "F4": 349,
            "G4": 392, "A4": 440, "B4": 494,
            "C5": 523, "D5": 587, "E5": 659, "F5": 698,
            "G5": 784, "A5": 880, "B5": 988,
        }
        self.beep(freq=hz.get(str(note_name).strip().upper(), 440), duration=duration, times=1)


class _E_Time:
    def __init__(self, tick_fn, get_ln):
        self._tick = tick_fn
        self._get_ln = get_ln
        self._mark = _pytime.perf_counter()

    def now(self):
        return _to_dec(_pytime.perf_counter(), line=self._get_ln())

    def clock(self):
        return _to_dec(_pytime.time(), line=self._get_ln())

    def start(self):
        self._mark = _pytime.perf_counter()
        return Decimal(0)

    def elapsed(self):
        return _to_dec(_pytime.perf_counter() - self._mark, line=self._get_ln())

    def sleep(self, seconds):
        ln = self._get_ln()
        sec = float(_to_dec(seconds, line=ln))
        if sec < 0:
            raise _EascoAbort("Thời gian chờ không được âm", line=ln)
        end_t = _pytime.perf_counter() + sec
        while True:
            self._tick(ln)
            rem = end_t - _pytime.perf_counter()
            if rem <= 0:
                break
            _pytime.sleep(min(0.02, rem))

    def wait(self, seconds):
        self.sleep(seconds)


def _norm_key(key_name):
    k = str(key_name).strip()
    m = {
        "left": "<Left>", "right": "<Right>", "up": "<Up>", "down": "<Down>",
        "space": "<space>", "enter": "<Return>", "esc": "<Escape>", "escape": "<Escape>",
    }
    low = k.lower()
    if low in m:
        return m[low]
    if k.startswith("<") and k.endswith(">"):
        return k
    if len(k) == 1:
        return f"<Key-{k}>"
    return f"<{k[0].upper()}{k[1:]}>"


class _E_Control:
    def __init__(self):
        self._wins = []
        self._press = []
        self._release = []
        self._held = set()

    def attach_window(self, tk_win):
        if tk_win is None or tk_win in self._wins:
            return
        self._wins.append(tk_win)
        tk_win.bind("<KeyPress>", self._on_p, add="+")
        tk_win.bind("<KeyRelease>", self._on_r, add="+")
        tk_win.focus_set()
        for seq, fn in self._press:
            tk_win.bind(seq, fn, add="+")
        for seq, fn in self._release:
            tk_win.bind(seq, fn, add="+")

    def _on_p(self, ev=None):
        if ev is not None:
            ks = (getattr(ev, "keysym", "") or "").lower()
            ch = (getattr(ev, "char", "") or "").lower()
            if ks:
                self._held.add(ks)
            if ch:
                self._held.add(ch)

    def _on_r(self, ev=None):
        if ev is not None:
            ks = (getattr(ev, "keysym", "") or "").lower()
            ch = (getattr(ev, "char", "") or "").lower()
            if ks:
                self._held.discard(ks)
            if ch:
                self._held.discard(ch)

    def ifpresskey(self, key_name, action):
        seq = _norm_key(key_name)

        def _h(ev=None):
            self._on_p(ev)
            if callable(action):
                action()

        self._press.append((seq, _h))
        for w in list(self._wins):
            try:
                w.bind(seq, _h, add="+")
                w.focus_set()
            except Exception:
                pass
        return True

    def on_release(self, key_name, action):
        seq = _norm_key(key_name)

        def _h(ev=None):
            self._on_r(ev)
            if callable(action):
                action()

        self._release.append((seq, _h))
        for w in list(self._wins):
            try:
                w.bind(seq, _h, add="+")
            except Exception:
                pass
        return True

    def pressed(self, key_name):
        k = str(key_name).strip().lower()
        alias = {"left": "left", "right": "right", "up": "up", "down": "down", "space": "space", "enter": "return", "esc": "escape", "escape": "escape"}
        return alias.get(k, k) in self._held


class _SelfEascoInterpreter:
    """Bộ phiên dịch ngôn ngữ Easco- 2.1 tự viết trực tiếp."""

    SUPPORTED_LIBS = {"math", "GUI", "os", "sound", "time", "control"}

    def __init__(self, out_cb, in_cb, gui_stage, on_gui_created, time_limit=10.0, precision=28):
        self.out_cb = out_cb
        self.in_cb = in_cb
        self.gui_stage = gui_stage
        self.on_gui_created = on_gui_created
        self.time_limit = float(time_limit)
        self.precision = max(1, int(precision))
        self._start_t = 0.0
        self._ticks = 0
        self._cur_line = 1
        self._vars = {}
        self._skipped = set()
        self._libs = set()
        self._shared_vars = []

    def _is_skipped(self, ab):
        if not self._skipped:
            return False
        if "ALL" in self._skipped or "*" in self._skipped:
            return True
        if getattr(ab, "is_tle", False) and "TLE" in self._skipped:
            return True
        return any(s.lower() in str(ab.msg).lower() for s in self._skipped)

    def _tick(self, ln=None):
        cur = ln if ln is not None else self._cur_line
        self._ticks += 1
        if (self._ticks & 1023) == 0:
            if (_pytime.perf_counter() - self._start_t) > self.time_limit:
                if "TLE" in self._skipped or "ALL" in self._skipped or "*" in self._skipped:
                    self._start_t = _pytime.perf_counter()
                    return
                raise _EascoAbort(f"Vượt quá giới hạn thời gian ({int(self.time_limit)}s)", line=cur, is_tle=True)

    def _auto_input(self, raw):
        if raw is None:
            return _EascoText("")
        s = str(raw)
        st = s.strip()
        if re.fullmatch(r"[+-]?\d+", st):
            return Decimal(st)
        if re.fullmatch(r"[+-]?(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?", st):
            try:
                return Decimal(st)
            except InvalidOperation:
                return _EascoText(s)
        return _EascoText(s)

    def _rewrite_round(self, expr_str, ln_expr):
        pat = re.compile(r"\bround\s*:\s*([+-]?(?:\d+(?:\.\d+)?|\.\d+|[A-Za-z_][A-Za-z0-9_]*))\s*\(")
        pos = 0
        while True:
            m = pat.search(expr_str, pos)
            if not m:
                break
            step_tok = m.group(1)
            open_i = m.end() - 1
            depth = 0
            close_i = -1
            in_q = None
            esc = False
            for idx in range(open_i, len(expr_str)):
                ch = expr_str[idx]
                if in_q:
                    if esc:
                        esc = False
                    elif ch == "\\":
                        esc = True
                    elif ch == in_q:
                        in_q = None
                    continue
                if ch in ('"', "'"):
                    in_q = ch
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        close_i = idx
                        break
            if close_i == -1:
                break
            inner = expr_str[open_i + 1 : close_i].strip()
            rep = f"_e_round_c({step_tok}, {ln_expr}, {inner})"
            expr_str = expr_str[: m.start()] + rep + expr_str[close_i + 1 :]
            pos = m.start() + len(rep)
        return expr_str

    def _wrap_arrays(self, seg):
        out = []
        i = 0
        n = len(seg)
        while i < n:
            ch = seg[i]
            if ch in ('"', "'"):
                q = ch
                out.append(ch)
                i += 1
                while i < n:
                    c = seg[i]
                    out.append(c)
                    if c == "\\" and i + 1 < n:
                        i += 1
                        out.append(seg[i])
                    elif c == q:
                        break
                    i += 1
                i += 1
                continue
            if ch == "[":
                j = len(out) - 1
                while j >= 0 and out[j].isspace():
                    j -= 1
                prev_c = out[j] if j >= 0 else ""
                is_idx = bool(prev_c) and (prev_c.isalnum() or prev_c in ("_", ")", "]"))
                if not is_idx:
                    depth = 0
                    end_i = -1
                    in_q = None
                    k = i
                    while k < n:
                        ck = seg[k]
                        if in_q:
                            if ck == "\\" and k + 1 < n:
                                k += 2
                                continue
                            if ck == in_q:
                                in_q = None
                            k += 1
                            continue
                        if ck in ('"', "'"):
                            in_q = ck
                        elif ck == "[":
                            depth += 1
                        elif ck == "]":
                            depth -= 1
                            if depth == 0:
                                end_i = k
                                break
                        k += 1
                    if end_i != -1:
                        out.append(f"_ARR([{self._wrap_arrays(seg[i + 1 : end_i])}])")
                        i = end_i + 1
                        continue
            out.append(ch)
            i += 1
        return "".join(out)

    def _to_py_expr(self, expr, ln_expr="_e_ln"):
        s = self._rewrite_round(expr.strip(), ln_expr)
        parts = re.split(r'("(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\')', s)
        for idx in range(1, len(parts), 2):
            parts[idx] = f"_TXT({parts[idx]})"
        for idx in range(0, len(parts), 2):
            seg = parts[idx]
            seg = re.sub(r"\.del\s*\(", ".del_(", seg)
            seg = self._wrap_arrays(seg)
            seg = seg.replace("^", "**")
            seg = re.sub(
                r'(?<![A-Za-z0-9_"\'\.])(\d+\.\d+|\.\d+|\d+)(?![A-Za-z0-9_"\'\.])',
                r'_D("\1")',
                seg,
            )
            parts[idx] = seg
        return "".join(parts)

    def _parse_tree(self, lines, start_no=1):
        tree = []
        i = 0
        while i < len(lines):
            ln = start_no + i
            raw = lines[i].replace("\t", "    ")
            st = raw.strip()
            if not st or st.startswith("//") or st.startswith("#"):
                i += 1
                continue
            ind = len(raw) - len(raw.lstrip(" "))
            if st.endswith(":"):
                sub_lines = []
                j = i + 1
                while j < len(lines):
                    sr = lines[j].replace("\t", "    ")
                    ss = sr.strip()
                    if not ss or ss.startswith("//") or ss.startswith("#"):
                        j += 1
                        continue
                    si = len(sr) - len(sr.lstrip(" "))
                    if si > ind:
                        sub_lines.append(sr[ind + 4 :] if len(sr) >= ind + 4 else sr.lstrip(" "))
                        j += 1
                    else:
                        break
                tree.append((ln, st, self._parse_tree(sub_lines, ln + 1)))
                i = j
            else:
                tree.append((ln, st, None))
                i += 1
        return tree

    def _collect_assigned(self, nodes):
        names = []
        if not nodes:
            return names
        for _, st, sub in nodes:
            m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)", st)
            if m and m.group(1) not in names:
                names.append(m.group(1))
            if sub:
                for sv in self._collect_assigned(sub):
                    if sv not in names:
                        names.append(sv)
        return names

    def _collect_fn_vars(self, nodes):
        names = []
        if not nodes:
            return names
        for _, st, sub in nodes:
            m_def = re.fullmatch(r"define\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*:", st)
            if m_def and sub:
                params = [p.strip() for p in m_def.group(2).split(",") if p.strip()]
                for v in self._collect_assigned(sub):
                    if v not in params and v not in names:
                        names.append(v)
            if sub:
                for sv in self._collect_fn_vars(sub):
                    if sv not in names:
                        names.append(sv)
        return names

    def _emit_lines(self, nodes, level=1, rep_idx=0):
        pad = "    " * level
        out = []
        if not nodes:
            out.append(f"{pad}pass")
            return out, rep_idx

        for ln, st, sub in nodes:
            for sv in self._shared_vars:
                out.append(f"{pad}if '{sv}' in _EV:")
                out.append(f"{pad}    {sv} = _EV['{sv}']")

            m_def = re.fullmatch(r"define\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*:", st)
            if m_def:
                fn_name = m_def.group(1)
                params = [p.strip() for p in m_def.group(2).split(",") if p.strip()]
                for p in params:
                    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", p):
                        raise _EascoAbort(f"Tham số hàm không hợp lệ trong '{st}'", line=ln)
                out.append(f"{pad}def {fn_name}({', '.join(params)}):")
                out.append(f"{pad}    _set_ln({ln})")
                init_v = []
                for v in self._collect_assigned(sub) + self._shared_vars:
                    if v not in params and v not in init_v:
                        init_v.append(v)
                for v in init_v:
                    out.append(f"{pad}    {v} = _EV.get('{v}', _D('0'))")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
                for v in init_v:
                    out.append(f"{pad}    _EV['{v}'] = {v}")
                continue

            if st == "return":
                out.append(f"{pad}return")
                continue
            if st.startswith("return "):
                out.append(f"{pad}return {self._to_py_expr(st[7:], str(ln))}")
                continue
            if st.startswith("else if ") and st.endswith(":"):
                out.append(f"{pad}elif _cond({self._to_py_expr(st[8:-1], str(ln))}):")
                out.append(f"{pad}    _set_ln({ln})")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
                continue
            if st == "else:":
                out.append(f"{pad}else:")
                out.append(f"{pad}    _set_ln({ln})")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
                continue

            out.append(f"{pad}_set_ln({ln})")
            if st == "forever:":
                out.append(f"{pad}while True:")
                out.append(f"{pad}    _tick({ln})")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
            elif re.fullmatch(r"skip\s*\(.+\)", st):
                out.append(f"{pad}pass")
            elif st == "break":
                out.append(f"{pad}break")
            elif st.startswith("for ") and " in " in st and st.endswith(":"):
                vp, ip = st[4:-1].strip().split(" in ", 1)
                vn = vp.strip()
                if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", vn):
                    raise _EascoAbort(f"Cú pháp vòng lặp không hợp lệ '{st}'", line=ln)
                out.append(f"{pad}for {vn} in {self._to_py_expr(ip.strip(), str(ln))}:")
                out.append(f"{pad}    _tick({ln})")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
            elif st.startswith("repeat ") and st.endswith(":"):
                rv = f"_r_{rep_idx}"
                rep_idx += 1
                out.append(f"{pad}for {rv} in range(max(0, int(float({self._to_py_expr(st[7:-1], str(ln))})))):")
                out.append(f"{pad}    _tick({ln})")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
            elif st.startswith("while ") and st.endswith(":"):
                out.append(f"{pad}while _cond({self._to_py_expr(st[6:-1], str(ln))}):")
                out.append(f"{pad}    _tick({ln})")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
            elif st.startswith("if ") and st.endswith(":"):
                out.append(f"{pad}if _cond({self._to_py_expr(st[3:-1], str(ln))}):")
                out.append(f"{pad}    _set_ln({ln})")
                body, rep_idx = self._emit_lines(sub, level + 1, rep_idx)
                out.extend(body)
            elif st.startswith("print "):
                out.append(f"{pad}_print({self._to_py_expr(st[6:], str(ln))})")
            else:
                m_ia = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\[(.+?)\]\s*=\s*(.+)", st)
                m_as = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)", st)
                if m_ia:
                    an = m_ia.group(1)
                    ie = self._to_py_expr(m_ia.group(2), str(ln))
                    re_ = self._to_py_expr(m_ia.group(3), str(ln))
                    stmt_py = f"{an}[{ie}] = {re_}"
                    try:
                        compile(stmt_py, "<e-idx>", "exec")
                    except Exception as exc:
                        raise _EascoAbort(f"Lỗi biểu thức '{st}': {exc}", line=ln)
                    out.append(f"{pad}{stmt_py}")
                elif m_as:
                    vn = m_as.group(1)
                    raw_rhs = m_as.group(2).strip()
                    rhs = self._to_py_expr(raw_rhs, str(ln))
                    try:
                        compile(rhs, "<e-rhs>", "eval")
                    except Exception as exc:
                        raise _EascoAbort(f"Lỗi biểu thức '{raw_rhs}': {exc}", line=ln)
                    if raw_rhs == vn:
                        out.append(f"{pad}if '{vn}' in _EV:")
                        out.append(f"{pad}    {vn} = _EV['{vn}']")
                    else:
                        out.append(f"{pad}{vn} = {rhs}")
                        out.append(f"{pad}_EV['{vn}'] = {vn}")
                        if vn == "prec":
                            out.append(f"{pad}_set_prec({vn}, {ln})")
                else:
                    if st.endswith(":"):
                        raise _EascoAbort(f"Cú pháp không hợp lệ '{st}'", line=ln)
                    pe = self._to_py_expr(st, str(ln))
                    try:
                        compile(pe, "<e-expr>", "eval")
                    except Exception as exc:
                        raise _EascoAbort(f"Lỗi biểu thức '{st}': {exc}", line=ln)
                    out.append(f"{pad}{pe}")

        return out, rep_idx

    def _build_env(self):
        ln_box = [1]

        def get_ln():
            return ln_box[0]

        def set_ln(n):
            ln_box[0] = n
            self._cur_line = n
            self._tick(n)

        def set_prec(p_val, ln=None):
            c_ln = ln if ln is not None else get_ln()
            p = int(_to_dec(p_val, line=c_ln))
            if p < 1:
                raise _EascoAbort("Độ chính xác Decimal phải >= 1", line=c_ln)
            getcontext().prec = p
            return p

        env = {
            "input": lambda prm="": self._auto_input(self.in_cb(str(prm) if prm is not None else "")),
            "str": lambda x: _fmt_val(x),
            "int": lambda x: Decimal(int(_to_dec(x, line=get_ln()))),
            "float": lambda x: x if isinstance(x, float) else float(_to_dec(x, line=get_ln())),
            "decimal": lambda x: _to_dec(x, line=get_ln()),
            "list": list,
            "len": lambda x: Decimal(len(x)),
            "abs": abs,
            "min": lambda *a: min(_flat_items(a, line=get_ln())),
            "max": lambda *a: max(_flat_items(a, line=get_ln())),
            "avg": lambda *a: (
                float(sum(_to_dec(x, line=get_ln()) for x in _flat_items(a, line=get_ln())) / Decimal(len(_flat_items(a, line=get_ln()))))
                if any(isinstance(x, float) for x in _flat_items(a, line=get_ln()))
                else sum(_to_dec(x, line=get_ln()) for x in _flat_items(a, line=get_ln())) / Decimal(len(_flat_items(a, line=get_ln())))
            ),
            "arrange": lambda arr, reverse=False: _EascoArray(sorted(arr, reverse=bool(reverse))),
            "range": lambda *a: _EascoArray(Decimal(n) for n in range(*[int(_to_dec(x, line=get_ln())) for x in a])),
            "round": lambda v, step=1, mode=None: _e_round(v, step=step, mode=mode, line=get_ln()),
            "set_prec": lambda p, ln=None: set_prec(p, ln),
            "_ARR": _EascoArray,
            "_TXT": _EascoText,
            "_D": Decimal,
            "_e_round_c": lambda stp, ln, v, mode=None: _e_round(v, step=stp, mode=mode, line=ln or get_ln()),
            "_print": lambda v: self.out_cb(_fmt_val(v)),
            "_set_prec": set_prec,
            "_tick": lambda ln: self._tick(ln),
            "_cond": lambda c: (self._tick(get_ln()), bool(c))[1],
            "_EV": self._vars,
            "_set_ln": set_ln,
            "_get_ln": get_ln,
        }

        ctrl = _E_Control() if "control" in self._libs else None
        if ctrl is not None:
            env["control"] = ctrl
        if "math" in self._libs:
            env["math"] = _E_Math(get_ln)
        if "GUI" in self._libs:
            gui = _EmbeddedGuiLib(get_ln, self.gui_stage, self.on_gui_created, ctrl=ctrl)
            orig_cv = gui.canvas

            def _cv_wrap(*args, **kwargs):
                w_c = orig_cv(*args, **kwargs)
                if w_c is not None:
                    w_c._rt = self
                return w_c

            gui.canvas = _cv_wrap
            env["GUI"] = gui
        if "os" in self._libs:
            env["os"] = _E_Os()
        if "sound" in self._libs:
            env["sound"] = _E_Sound(get_ln)
        if "time" in self._libs:
            env["time"] = _E_Time(self._tick, get_ln)

        return env

    def run(self, source_code):
        getcontext().prec = self.precision
        self._vars.clear()
        self._ticks = 0
        self._cur_line = 1
        lines = source_code.splitlines()

        self._libs = set()
        self._skipped = set()
        for raw in lines:
            st = raw.strip()
            if st.startswith("//"):
                continue
            if st.startswith("#"):
                m = re.fullmatch(r"#\s*([A-Za-z_][A-Za-z0-9_]*)", st)
                if m:
                    self._libs.add(m.group(1))
            ms = re.fullmatch(r"skip\s*\(\s*([A-Za-z_][A-Za-z0-9_]*|\*|'[^']+'|\"[^\"]+\")\s*\)", st)
            if ms:
                tok = ms.group(1).strip("'\"")
                self._skipped.add(tok.upper() if tok.lower() in ("tle", "all") else tok)

        tree = self._parse_tree(lines, 1)
        self._shared_vars = self._collect_fn_vars(tree)
        body_lines, _ = self._emit_lines(tree, 1)
        py_src = "def _run_e():\n" + "\n".join(body_lines) + "\n"

        env = self._build_env()
        get_ln = env["_get_ln"]
        try:
            code_obj = compile(py_src, "<e-self>", "exec")
            env["__builtins__"] = {}
            exec(code_obj, env)
            self._start_t = _pytime.perf_counter()
            env["_run_e"]()
        except _EascoAbort as ab:
            if self._is_skipped(ab):
                return
            self.out_cb(f"[!] Dòng {ab.line}: {ab.msg}")
        except NameError as ne:
            m = re.search(r"name '([A-Za-z_][A-Za-z0-9_]*)' is not defined", str(ne))
            ln = get_ln()
            if m and m.group(1) in self.SUPPORTED_LIBS and m.group(1) not in self._libs:
                self.out_cb(f"[!] Dòng {ln}: Chưa khai báo thư viện #{m.group(1)}")
            else:
                self.out_cb(f"[!] Dòng {ln}: Tên không xác định ({ne})")
        except ZeroDivisionError:
            self.out_cb(f"[!] Dòng {get_ln()}: Không thể chia cho 0")
        except IndexError as ie:
            self.out_cb(f"[!] Dòng {get_ln()}: Chỉ mục vượt giới hạn ({ie})")
        except TypeError as te:
            self.out_cb(f"[!] Dòng {get_ln()}: Lỗi kiểu dữ liệu ({te})")
        except (ValueError, InvalidOperation) as ve:
            self.out_cb(f"[!] Dòng {get_ln()}: Lỗi giá trị ({ve})")
        except Exception as ex:
            self.out_cb(f"[!] Dòng {get_ln()}: {ex}")


CONFIG_PATH = _os.path.join(_os.path.expanduser("~"), ".easco_minus_21_studio_config.json")

LANG_40 = {
    'vi': ('Tiếng Việt (VI)', 'ltr', 'Easco- 2.1', 'Mở', 'Lưu', 'Xóa', 'Sắp gọn', 'Tìm', 'Hàm ƒ', 'Vừa khung', 'Cài đặt', 'Hướng dẫn', 'Đầu ra', 'Giao diện', 'Đổi sang khối khác', 'Thu gọn / Mở rộng', 'Nhân bản', 'Xóa khối', 'Nhập liệu', 'Nhập giá trị:', 'Đóng', 'Áp dụng', 'Chế độ giao diện:', 'Tối', 'Sáng', 'Ngôn ngữ:', 'Độ chính xác số thập phân:', 'Giới hạn thời gian (giây):', 'Đã lưu tệp .ecm', 'Không tìm thấy khối phù hợp.', 'Chưa có màn hình giao diện nào chạy.\nThêm khối Giao diện và bấm Chạy (F5).', 'Khi bấm chạy', 'Lặp lại', 'Lặp trong khi', 'Với mỗi', 'Lặp mãi mãi', 'Nếu', 'Nếu không thì', 'Ngược lại', 'Thoát vòng lặp', 'Hiển thị', 'Hỏi & nhập', 'Ghi chú:', 'Đặt', 'Thay đổi', 'Trả về kết quả', 'Bỏ qua lỗi', 'Tạo hàm', 'Gọi hàm'),
    'en': ('English (EN)', 'ltr', 'Easco- 2.1', 'Open', 'Save', 'Clear', 'Tidy', 'Find', 'Functions ƒ', 'Fit', 'Settings', 'Guide', 'Output', 'Interface', 'Switch block', 'Collapse / Expand', 'Duplicate', 'Delete block', 'Input', 'Enter value:', 'Close', 'Apply', 'Theme mode:', 'Dark', 'Light', 'Language:', 'Decimal precision:', 'Time limit (sec):', 'Saved .ecm file', 'No matching block found.', 'No interface screen running.\nAdd Interface blocks and click Run (F5).', 'When run clicked', 'Repeat', 'While', 'For each', 'Repeat forever', 'If', 'Else if', 'Otherwise', 'Exit loop', 'Show', 'Ask & input', 'Note:', 'Set', 'Change', 'Return result', 'Ignore error', 'Create function', 'Call function'),
    'ar': ('العربية (AR)', 'rtl', 'Easco- 2.1', 'فتح', 'حفظ', 'مسح', 'ترتيب', 'بحث', 'الدوال ƒ', 'ملاءمة', 'الإعدادات', 'الدليل', 'المخرجات', 'الواجهة', 'تبديل اللبنة', 'طي / توسيع', 'تكرار', 'حذف اللبنة', 'إدخال', 'أدخل قيمة:', 'إغلاق', 'تطبيق', 'نمط الواجهة:', 'داكن', 'فاتح', 'اللغة:', 'دقة الأرقام العشرية:', 'حد الوقت (ثانية):', 'تم حفظ ملف .ecm', 'لم يتم العثور على لبنة مطابقة.', 'لا توجد شاشة واجهة نشطة.\nأضف لبنات الواجهة واضغط تشغيل (F5).', 'عند النقر على تشغيل', 'كرر', 'طالما', 'لكل', 'كرر للأبد', 'إذا', 'وإلا إذا', 'وإلا', 'اخرج من التكرار', 'اعرض', 'اسأل وأدخل', 'ملاحظة:', 'اجعل', 'غيّر', 'أرجع النتيجة', 'تجاهل الخطأ', 'أنشئ دالة', 'استدعِ دالة'),
    'zh': ('简体中文 (ZH)', 'ltr', 'Easco- 2.1', '打开', '保存', '清除', '整理', '查找', '函数 ƒ', '适应', '设置', '指南', '输出', '界面', '切换积木', '折叠 / 展开', '复制', '删除积木', '输入', '输入值：', '关闭', '应用', '界面主题：', '深色', '浅色', '语言：', '小数精度：', '时间限制（秒）：', '已保存 .ecm 文件', '未找到匹配的积木。', '尚无界面屏幕运行。\n添加界面积木并点击运行 (F5)。', '当点击运行', '重复', '当满足时重复', '对于每个', '永远重复', '如果', '否则如果', '否则', '退出循环', '显示', '询问并输入', '备注：', '设为', '改变', '返回结果', '忽略错误', '创建函数', '调用函数'),
    'ru': ('Русский (RU)', 'ltr', 'Easco- 2.1', 'Открыть', 'Сохранить', 'Очистить', 'Порядок', 'Поиск', 'Функции ƒ', 'Вписать', 'Настройки', 'Справка', 'Вывод', 'Экран', 'Сменить блок', 'Свернуть / Развернуть', 'Дублировать', 'Удалить блок', 'Ввод', 'Введите значение:', 'Закрыть', 'Применить', 'Тема:', 'Тёмная', 'Светлая', 'Язык:', 'Точность десятичных:', 'Лимит времени (сек):', 'Файл .ecm сохранён', 'Подходящий блок не найден.', 'Экран интерфейса не активен.\nДобавьте блоки экрана и нажмите Запуск (F5).', 'При нажатии запуска', 'Повторить', 'Пока', 'Для каждого', 'Повторять вечно', 'Если', 'Иначе если', 'Иначе', 'Выйти из цикла', 'Показать', 'Спросить и ввести', 'Заметка:', 'Задать', 'Изменить', 'Вернуть результат', 'Пропустить ошибку', 'Создать функцию', 'Вызвать функцию'),
    'kk': ('Қазақша (KK)', 'ltr', 'Easco- 2.1', 'Ашу', 'Сақтау', 'Тазарту', 'Реттеу', 'Іздеу', 'Функциялар ƒ', 'Сыйдыру', 'Баптау', 'Нұсқаулық', 'Шығыс', 'Экран', 'Блокты ауыстыру', 'Жинау / Жаю', 'Көшірмелеу', 'Блокты жою', 'Енгізу', 'Мәнді енгізіңіз:', 'Жабу', 'Қолдану', 'Тема:', 'Қараңғы', 'Ашық', 'Тіл:', 'Ондық дәлдік:', 'Уақыт шегі (сек):', '.ecm файлы сақталды', 'Сәйкес блок табылмады.', 'Белсенді экран жоқ.\nЭкран блоктарын қосып, Іске қосу (F5) басыңыз.', 'Іске қосқанда', 'Қайталау', 'Әзірше', 'Әрбір', 'Мәңгі қайталау', 'Егер', 'Әйтпесе егер', 'Әйтпесе', 'Циклден шығу', 'Көрсету', 'Сұрау және енгізу', 'Ескертпе:', 'Орнату', 'Өзгерту', 'Нәтижені қайтару', 'Қатені елемеу', 'Функция құру', 'Функцияны шақыру'),
    'la': ('Latina (LA)', 'ltr', 'Easco- 2.1', 'Aperire', 'Servare', 'Delere', 'Ordinare', 'Quaerere', 'Functiones ƒ', 'Aptare', 'Optiones', 'Dux', 'Exitus', 'Scaena', 'Mutare caudicem', 'Contrahere / Expandere', 'Duplicare', 'Removere caudicem', 'Intrare', 'Valor:', 'Claudere', 'Applicare', 'Aspectus:', 'Obscurus', 'Clarus', 'Lingua:', 'Praecisio decimalis:', 'Limes temporis (sec):', 'Scapus .ecm servatus', 'Nullus caudex repertus.', 'Nulla scaena activa.\nAdde caudices scaenae et preme (F5).', 'Cum curritur', 'Iterare', 'Dum', 'Per omne', 'Semper iterare', 'Si', 'Sin autem', 'Aliter', 'Exire cyclo', 'Monstrare', 'Rogare et intrare', 'Nota:', 'Ponere', 'Mutare', 'Reddere eventum', 'Neglegere errorem', 'Creare functionem', 'Vocare functionem'),
    'ja': ('日本語 (JA)', 'ltr', 'Easco- 2.1', '開く', '保存', 'クリア', '整列', '検索', '関数 ƒ', '全体表示', '設定', 'ガイド', '出力', '画面', 'ブロック切替', '折りたたみ / 展開', '複製', 'ブロック削除', '入力', '値を入力：', '閉じる', '適用', 'テーマ：', 'ダーク', 'ライト', '言語：', '小数精度：', '制限時間（秒）：', '.ecm ファイルを保存しました', '一致するブロックが見つかりません。', '画面が実行されていません。\n画面ブロックを追加して実行 (F5) を押してください。', '実行時', '繰り返す', 'の間繰り返す', 'の各要素について', 'ずっと繰り返す', 'もし', 'そうでなくもし', 'そうでなければ', 'ループを抜ける', '表示する', '質問して入力', 'メモ：', 'にする', '変える', '結果を返す', 'エラーを無視', '関数を作成', '関数を呼び出す'),
    'ko': ('한국어 (KO)', 'ltr', 'Easco- 2.1', '열기', '저장', '지우기', '정렬', '찾기', '함수 ƒ', '맞춤', '설정', '안내', '출력', '화면', '블록 바꾸기', '접기 / 펼치기', '복제', '블록 삭제', '입력', '값 입력:', '닫기', '적용', '테마:', '다크', '라이트', '언어:', '소수점 정밀도:', '시간 제한 (초):', '.ecm 파일 저장됨', '일치하는 블록이 없습니다.', '실행 중인 화면이 없습니다.\n화면 블록을 추가하고 실행(F5)을 누르세요.', '실행 클릭 시', '반복하기', '인 동안 반복', '각 항목에 대해', '무한 반복', '만약', '아니면 만약', '그렇지 않으면', '반복 나가기', '보여주기', '묻고 입력받기', '메모:', '정하기', '바꾸기', '결과 반환', '오류 무시', '함수 만들기', '함수 호출'),
    'fr': ('Français (FR)', 'ltr', 'Easco- 2.1', 'Ouvrir', 'Enregistrer', 'Effacer', 'Ranger', 'Chercher', 'Fonctions ƒ', 'Ajuster', 'Paramètres', 'Guide', 'Sortie', 'Interface', 'Changer de bloc', 'Réduire / Développer', 'Dupliquer', 'Supprimer le bloc', 'Entrée', 'Valeur :', 'Fermer', 'Appliquer', 'Thème :', 'Sombre', 'Clair', 'Langue :', 'Précision décimale :', 'Limite de temps (s) :', 'Fichier .ecm enregistré', 'Aucun bloc correspondant.', 'Aucun écran actif.\nAjoutez des blocs Interface et cliquez sur Exécuter (F5).', 'Au clic Exécuter', 'Répéter', 'Tant que', 'Pour chaque', "Répéter à l'infini", 'Si', 'Sinon si', 'Sinon', 'Sortir de la boucle', 'Afficher', 'Demander et saisir', 'Note :', 'Définir', 'Modifier', 'Renvoyer le résultat', "Ignorer l'erreur", 'Créer une fonction', 'Appeler la fonction'),
    'de': ('Deutsch (DE)', 'ltr', 'Easco- 2.1', 'Öffnen', 'Speichern', 'Löschen', 'Ordnen', 'Suchen', 'Funktionen ƒ', 'Einpassen', 'Einstellungen', 'Anleitung', 'Ausgabe', 'Oberfläche', 'Block wechseln', 'Ein-/Ausklappen', 'Duplizieren', 'Block löschen', 'Eingabe', 'Wert eingeben:', 'Schließen', 'Übernehmen', 'Design:', 'Dunkel', 'Hell', 'Sprache:', 'Dezimalgenauigkeit:', 'Zeitlimit (Sek.):', '.ecm-Datei gespeichert', 'Kein passender Block gefunden.', 'Keine Oberfläche aktiv.\nOberflächen-Blöcke hinzufügen und Start (F5) klicken.', 'Bei Start', 'Wiederhole', 'Solange', 'Für jedes', 'Dauerhaft wiederholen', 'Falls', 'Sonst falls', 'Sonst', 'Schleife verlassen', 'Anzeigen', 'Fragen & eingeben', 'Notiz:', 'Setze', 'Ändere', 'Ergebnis zurückgeben', 'Fehler ignorieren', 'Funktion erstellen', 'Funktion aufrufen'),
    'es': ('Español (ES)', 'ltr', 'Easco- 2.1', 'Abrir', 'Guardar', 'Borrar', 'Ordenar', 'Buscar', 'Funciones ƒ', 'Ajustar', 'Ajustes', 'Guía', 'Salida', 'Interfaz', 'Cambiar bloque', 'Contraer / Expandir', 'Duplicar', 'Eliminar bloque', 'Entrada', 'Ingrese valor:', 'Cerrar', 'Aplicar', 'Tema:', 'Oscuro', 'Claro', 'Idioma:', 'Precisión decimal:', 'Límite de tiempo (seg):', 'Archivo .ecm guardado', 'No se encontró ningún bloque.', 'No hay pantalla activa.\nAñade bloques de Interfaz y pulsa Ejecutar (F5).', 'Al ejecutar', 'Repetir', 'Mientras', 'Para cada', 'Repetir por siempre', 'Si', 'Sino si', 'De lo contrario', 'Salir del bucle', 'Mostrar', 'Preguntar e ingresar', 'Nota:', 'Fijar', 'Cambiar', 'Devolver resultado', 'Ignorar error', 'Crear función', 'Llamar función'),
    'pt': ('Português (PT)', 'ltr', 'Easco- 2.1', 'Abrir', 'Salvar', 'Limpar', 'Organizar', 'Buscar', 'Funções ƒ', 'Ajustar', 'Configurações', 'Guia', 'Saída', 'Interface', 'Trocar bloco', 'Recolher / Expandir', 'Duplicar', 'Excluir bloco', 'Entrada', 'Digite o valor:', 'Fechar', 'Aplicar', 'Tema:', 'Escuro', 'Claro', 'Idioma:', 'Precisão decimal:', 'Limite de tempo (seg):', 'Arquivo .ecm salvo', 'Nenhum bloco encontrado.', 'Nenhuma tela ativa.\nAdicione blocos de Interface e clique em Executar (F5).', 'Ao executar', 'Repetir', 'Enquanto', 'Para cada', 'Repetir para sempre', 'Se', 'Senão se', 'Caso contrário', 'Sair do laço', 'Mostrar', 'Perguntar e inserir', 'Nota:', 'Definir', 'Alterar', 'Retornar resultado', 'Ignorar erro', 'Criar função', 'Chamar função'),
    'it': ('Italiano (IT)', 'ltr', 'Easco- 2.1', 'Apri', 'Salva', 'Pulisci', 'Riordina', 'Trova', 'Funzioni ƒ', 'Adatta', 'Impostazioni', 'Guida', 'Output', 'Interfaccia', 'Cambia blocco', 'Comprimi / Espandi', 'Duplica', 'Elimina blocco', 'Input', 'Inserisci valore:', 'Chiudi', 'Applica', 'Tema:', 'Scuro', 'Chiaro', 'Lingua:', 'Precisione decimale:', 'Limite tempo (sec):', 'File .ecm salvato', 'Nessun blocco trovato.', 'Nessuna schermata attiva.\nAggiungi blocchi Interfaccia e premi Esegui (F5).', "All'avvio", 'Ripeti', 'Mentre', 'Per ogni', 'Ripeti per sempre', 'Se', 'Altrimenti se', 'Altrimenti', 'Esci dal ciclo', 'Mostra', 'Chiedi e inserisci', 'Nota:', 'Imposta', 'Cambia', 'Restituisci risultato', 'Ignora errore', 'Crea funzione', 'Chiama funzione'),
    'id': ('Bahasa Indonesia (ID)', 'ltr', 'Easco- 2.1', 'Buka', 'Simpan', 'Hapus', 'Rapikan', 'Cari', 'Fungsi ƒ', 'Pas', 'Pengaturan', 'Panduan', 'Keluaran', 'Antarmuka', 'Ganti blok', 'Ciutkan / Perluas', 'Gandakan', 'Hapus blok', 'Masukan', 'Masukkan nilai:', 'Tutup', 'Terapkan', 'Tema:', 'Gelap', 'Terang', 'Bahasa:', 'Presisi desimal:', 'Batas waktu (detik):', 'File .ecm tersimpan', 'Blok tidak ditemukan.', 'Belum ada layar aktif.\nTambah blok Antarmuka lalu klik Jalankan (F5).', 'Saat dijalankan', 'Ulangi', 'Selama', 'Untuk setiap', 'Ulangi selamanya', 'Jika', 'Jika tidak jika', 'Jika tidak', 'Keluar dari perulangan', 'Tampilkan', 'Tanya & masukkan', 'Catatan:', 'Atur', 'Ubah', 'Kembalikan hasil', 'Abaikan galat', 'Buat fungsi', 'Panggil fungsi'),
    'ms': ('Bahasa Melayu (MS)', 'ltr', 'Easco- 2.1', 'Buka', 'Simpan', 'Padam', 'Susun', 'Cari', 'Fungsi ƒ', 'Muat', 'Tetapan', 'Panduan', 'Output', 'Antaramuka', 'Tukar blok', 'Lipat / Kembang', 'Salin', 'Padam blok', 'Input', 'Masukkan nilai:', 'Tutup', 'Guna', 'Tema:', 'Gelap', 'Terang', 'Bahasa:', 'Ketepatan perpuluhan:', 'Had masa (saat):', 'Fail .ecm disimpan', 'Tiada blok sepadan.', 'Tiada skrin aktif.\nTambah blok Antaramuka dan klik Jalankan (F5).', 'Bila dijalankan', 'Ulang', 'Selagi', 'Untuk setiap', 'Ulang selamanya', 'Jika', 'Jika tidak jika', 'Sebaliknya', 'Keluar gelung', 'Papar', 'Tanya & masuk', 'Nota:', 'Tetapkan', 'Ubah', 'Pulangkan hasil', 'Abaikan ralat', 'Cipta fungsi', 'Panggil fungsi'),
    'th': ('ไทย (TH)', 'ltr', 'Easco- 2.1', 'เปิด', 'บันทึก', 'ล้าง', 'จัดระเบียบ', 'ค้นหา', 'ฟังก์ชัน ƒ', 'พอดีจอ', 'ตั้งค่า', 'คู่มือ', 'ผลลัพธ์', 'หน้าจอ', 'เปลี่ยนบล็อก', 'ย่อ / ขยาย', 'ทำซ้ำ', 'ลบบล็อก', 'นำเข้า', 'ป้อนค่า:', 'ปิด', 'นำไปใช้', 'ธีม:', 'มืด', 'สว่าง', 'ภาษา:', 'ความละเอียดทศนิยม:', 'จำกัดเวลา (วินาที):', 'บันทึกไฟล์ .ecm แล้ว', 'ไม่พบบล็อกที่ตรงกัน', 'ยังไม่มีหน้าจอทำงาน\nเพิ่มบล็อกหน้าจอแล้วกดเริ่ม (F5)', 'เมื่อกดเริ่ม', 'ทำซ้ำ', 'ตราบใดที่', 'สำหรับแต่ละ', 'ทำซ้ำตลอดไป', 'ถ้า', 'มิฉะนั้นถ้า', 'มิฉะนั้น', 'ออกจากลูป', 'แสดง', 'ถามและรับค่า', 'บันทึก:', 'กำหนด', 'เปลี่ยน', 'ส่งคืนผลลัพธ์', 'ข้ามข้อผิดพลาด', 'สร้างฟังก์ชัน', 'เรียกใช้ฟังก์ชัน'),
    'tr': ('Türkçe (TR)', 'ltr', 'Easco- 2.1', 'Aç', 'Kaydet', 'Temizle', 'Düzenle', 'Bul', 'Fonksiyonlar ƒ', 'Sığdır', 'Ayarlar', 'Rehber', 'Çıktı', 'Arayüz', 'Bloğu değiştir', 'Daralt / Genişlet', 'Çoğalt', 'Bloğu sil', 'Girdi', 'Değer girin:', 'Kapat', 'Uygula', 'Tema:', 'Koyu', 'Açık', 'Dil:', 'Ondalık hassasiyet:', 'Süre sınırı (sn):', '.ecm dosyası kaydedildi', 'Uygun blok bulunamadı.', 'Aktif arayüz ekranı yok.\nArayüz blokları ekleyip Çalıştır (F5) basın.', 'Çalıştırılınca', 'Tekrarla', 'Şartıyla', 'Her bir', 'Sonsuza dek tekrarla', 'Eğer', 'Değilse eğer', 'Değilse', 'Döngüden çık', 'Göster', 'Sor ve gir', 'Not:', 'Ayarla', 'Değiştir', 'Sonucu döndür', 'Hatayı yoksay', 'Fonksiyon oluştur', 'Fonksiyon çağır'),
    'hi': ('हिन्दी (HI)', 'ltr', 'Easco- 2.1', 'खोलें', 'सहेजें', 'मिटाएं', 'व्यवस्थित', 'खोजें', 'फ़ंक्शन ƒ', 'फ़िट', 'सेटिंग', 'मार्गदर्शिका', 'आउटपुट', 'इंटरफ़ेस', 'ब्लॉक बदलें', 'समेजें / फैलाएं', 'प्रतिलिपि', 'ब्लॉक हटाएं', 'इनपुट', 'मान दर्ज करें:', 'बंद करें', 'लागू करें', 'थीम:', 'डार्क', 'लाइट', 'भाषा:', 'दशमलव सटीकता:', 'समय सीमा (सेकंड):', '.ecm फ़ाइल सहेजी गई', 'कोई मेल खाता ब्लॉक नहीं मिला।', 'कोई इंटरफ़ेस स्क्रीन सक्रिय नहीं है।\nइंटरफ़ेस ब्लॉक जोड़ें और चलाएं (F5) दबाएं।', 'चलाने पर', 'दोहराएं', 'जब तक', 'प्रत्येक', 'हमेशा दोहराएं', 'यदि', 'अन्यथा यदि', 'अन्यथा', 'लूप से बाहर निकलें', 'दिखाएं', 'पूछें और दर्ज करें', 'नोट:', 'सेट करें', 'बदलें', 'परिणाम लौटाएं', 'त्रुटि अनदेखी करें', 'फ़ंक्शन बनाएं', 'फ़ंक्शन कॉल करें'),
    'bn': ('বাংলা (BN)', 'ltr', 'Easco- 2.1', 'খুলুন', 'সংরক্ষণ', 'মুছুন', 'সাজান', 'খুঁজুন', 'ফাংশন ƒ', 'ফিট', 'সেটিং', 'নির্দেশিকা', 'আউটপুট', 'ইন্টারফেস', 'ব্লক বদলান', 'সঙ্কুচিত / প্রসারিত', 'কপি', 'ব্লক মুছুন', 'ইনপুট', 'মান লিখুন:', 'বন্ধ করুন', 'প্রয়োগ করুন', 'থিম:', 'ডার্ক', 'লাইট', 'ভাষা:', 'দশমিক নির্ভুলতা:', 'সময় সীমা (সেকেন্ড):', '.ecm ফাইল সংরক্ষিত হয়েছে', 'কোনো মিল খুঁজে পাওয়া যায়নি।', 'কোনো ইন্টারফেস স্ক্রিন সক্রিয় নেই।\nইন্টারফেস ব্লক যোগ করে চালান (F5) চাপুন।', 'চালানোর সময়', 'পুনরাবৃত্তি', 'যতক্ষণ', 'প্রতিটি', 'চিরকাল পুনরাবৃত্তি', 'যদি', 'নতুবা যদি', 'নতুবা', 'লুপ থেকে বের হন', 'দেখান', 'জিজ্ঞাসা ও ইনপুট', 'নোট:', 'সেট করুন', 'পরিবর্তন করুন', 'ফলাফল ফেরত দিন', 'ত্রুটি উপেক্ষা করুন', 'ফাংশন তৈরি করুন', 'ফাংশন কল করুন'),
    'ur': ('اردو (UR)', 'rtl', 'Easco- 2.1', 'کھولیں', 'محفوظ کریں', 'صاف کریں', 'ترتیب', 'تلاش', 'فنکشنز ƒ', 'فٹ', 'ترتیبات', 'رہنما', 'آؤٹ پٹ', 'انٹرفیس', 'بلاک تبدیل کریں', 'سمیٹیں / پھیلائیں', 'نقل', 'بلاک حذف کریں', 'ان پٹ', 'قدر درج کریں:', 'بند کریں', 'لاگو کریں', 'تھیم:', 'ڈارک', 'لائٹ', 'زبان:', 'اعشاریہ درستگی:', 'وقت کی حد (سیکنڈ):', '.ecm فائل محفوظ ہوگئی', 'کوئی مماثل بلاک نہیں ملا۔', 'کوئی انٹرفیس اسکرین فعال نہیں ہے۔\nانٹرفیس بلاکس شامل کریں اور چلائیں (F5) دبائیں۔', 'چلانے پر', 'دہرائیں', 'جب تک', 'ہر ایک', 'ہمیشہ دہرائیں', 'اگر', 'ورنہ اگر', 'ورنہ', 'لوپ سے باہر نکلیں', 'دکھائیں', 'پوچھیں اور درج کریں', 'نوٹ:', 'مقرر کریں', 'تبدیل کریں', 'نتیجہ واپس کریں', 'خرابی نظر انداز کریں', 'فنکشن بنائیں', 'فنکشن چلائیں'),
    'fa': ('فارسی (FA)', 'rtl', 'Easco- 2.1', 'باز کردن', 'ذخیره', 'پاک کردن', 'مرتب\u200cسازی', 'جستجو', 'توابع ƒ', 'مناسب', 'تنظیمات', 'راهنما', 'خروجی', 'رابط کاربری', 'تغییر بلوک', 'جمع کردن / باز کردن', 'تکثیر', 'حذف بلوک', 'ورودی', 'مقدار را وارد کنید:', 'بستن', 'اعمال', 'پوسته:', 'تیره', 'روشن', 'زبان:', 'دقت اعشار:', 'محدودیت زمان (ثانیه):', 'فایل .ecm ذخیره شد', 'بلوک همخوانی پیدا نشد.', 'صفحه رابط کاربری فعالی نیست.\nبلوک\u200cهای رابط را اضافه کنید و اجرا (F5) را بزنید.', 'هنگام اجرا', 'تکرار کن', 'تا زمانی که', 'برای هر', 'همیشه تکرار کن', 'اگر', 'وگرنه اگر', 'وگرنه', 'خروج از حلقه', 'نمایش بده', 'بپرس و وارد کن', 'یادداشت:', 'تنظیم کن', 'تغییر بده', 'نتیجه را برگردان', 'نادیده گرفتن خطا', 'ساخت تابع', 'فراخوانی تابع'),
    'he': ('עברית (HE)', 'rtl', 'Easco- 2.1', 'פתח', 'שמור', 'נקה', 'סדר', 'חפש', 'פונקציות ƒ', 'התאם', 'הגדרות', 'מדריך', 'פלט', 'ממשק', 'החלף בלוק', 'כווץ / הרחב', 'שכפל', 'מחק בלוק', 'קלט', 'הזן ערך:', 'סגור', 'החל', 'ערכת נושא:', 'כהה', 'בהיר', 'שפה:', 'דיוק עשרוני:', 'מגבלת זמן (שניות):', 'קובץ .ecm נשמר', 'לא נמצא בלוק תואם.', 'אין מסך ממשק פעיל.\nהוסף בלוקי ממשק ולחץ הפעל (F5).', 'בעת הפעלה', 'חזור', 'כל עוד', 'לכל', 'חזור לנצח', 'אם', 'אחרת אם', 'אחרת', 'צא מהלולאה', 'הצג', 'שאל והזן', 'הערה:', 'קבע', 'שנה', 'החזר תוצאה', 'התעלם משגיאה', 'צור פונקציה', 'קרא לפונקציה'),
    'nl': ('Nederlands (NL)', 'ltr', 'Easco- 2.1', 'Openen', 'Opslaan', 'Wissen', 'Ordenen', 'Zoeken', 'Functies ƒ', 'Passend', 'Instellingen', 'Handleiding', 'Uitvoer', 'Interface', 'Blok wisselen', 'In-/uitklappen', 'Dupliceren', 'Blok verwijderen', 'Invoer', 'Waarde invoeren:', 'Sluiten', 'Toepassen', 'Thema:', 'Donker', 'Licht', 'Taal:', 'Decimale precisie:', 'Tijdslimiet (sec):', '.ecm-bestand opgeslagen', 'Geen overeenkomend blok.', 'Geen interfacescherm actief.\nVoeg Interface-blokken toe en klik op Uitvoeren (F5).', 'Bij uitvoeren', 'Herhaal', 'Zolang', 'Voor elk', 'Herhaal voor altijd', 'Als', 'Anders als', 'Anders', 'Verlaat lus', 'Toon', 'Vraag & invoer', 'Notitie:', 'Stel in', 'Wijzig', 'Geef resultaat terug', 'Negeer fout', 'Maak functie', 'Roep functie aan'),
    'pl': ('Polski (PL)', 'ltr', 'Easco- 2.1', 'Otwórz', 'Zapisz', 'Wyczyść', 'Porządkuj', 'Szukaj', 'Funkcje ƒ', 'Dopasuj', 'Ustawienia', 'Przewodnik', 'Wynik', 'Interfejs', 'Zmień blok', 'Zwiń / Rozwiń', 'Duplikuj', 'Usuń blok', 'Wejście', 'Wpisz wartość:', 'Zamknij', 'Zastosuj', 'Motyw:', 'Ciemny', 'Jasny', 'Język:', 'Precyzja dziesiętna:', 'Limit czasu (sek.):', 'Zapisano plik .ecm', 'Nie znaleziono bloku.', 'Brak aktywnego ekranu.\nDodaj bloki Interfejsu i kliknij Uruchom (F5).', 'Po uruchomieniu', 'Powtórz', 'Dopóki', 'Dla każdego', 'Powtarzaj wiecznie', 'Jeśli', 'W przeciwnym razie jeśli', 'W przeciwnym razie', 'Wyjdź z pętli', 'Pokaż', 'Zapytaj i wpisz', 'Notatka:', 'Ustaw', 'Zmień', 'Zwróć wynik', 'Ignoruj błąd', 'Utwórz funkcję', 'Wywołaj funkcję'),
    'uk': ('Українська (UK)', 'ltr', 'Easco- 2.1', 'Відкрити', 'Зберегти', 'Очистити', 'Упорядкувати', 'Пошук', 'Функції ƒ', 'Вмістити', 'Налаштування', 'Довідка', 'Вивід', 'Екран', 'Змінити блок', 'Згорнути / Розгорнути', 'Дублювати', 'Видалити блок', 'Введення', 'Введіть значення:', 'Закрити', 'Застосувати', 'Тема:', 'Темна', 'Світла', 'Мова:', 'Точність десяткових:', 'Ліміт часу (сек):', 'Файл .ecm збережено', 'Відповідний блок не знайдено.', 'Екран інтерфейсу не активний.\nДодайте блоки екрана та натисніть Запуск (F5).', 'При запуску', 'Повторити', 'Поки', 'Для кожного', 'Повторювати вічно', 'Якщо', 'Інакше якщо', 'Інакше', 'Вийти з циклу', 'Показати', 'Запитати та ввести', 'Нотатка:', 'Задати', 'Змінити', 'Повернути результат', 'Ігнорувати помилку', 'Створити функцію', 'Викликати функцію'),
    'cs': ('Čeština (CZ)', 'ltr', 'Easco- 2.1', 'Otevřít', 'Uložit', 'Vymazat', 'Uspořádat', 'Hledat', 'Funkce ƒ', 'Přizpůsobit', 'Nastavení', 'Příručka', 'Výstup', 'Rozhraní', 'Změnit blok', 'Sbalit / Rozbalit', 'Duplikovat', 'Smazat blok', 'Vstup', 'Zadejte hodnotu:', 'Zavřít', 'Použít', 'Motiv:', 'Tmavý', 'Světlý', 'Jazyk:', 'Desetinná přesnost:', 'Časový limit (s):', 'Soubor .ecm uložen', 'Žádný odpovídající blok.', 'Žádná obrazovka není aktivní.\nPřidejte bloky Rozhraní a klikněte na Spustit (F5).', 'Při spuštění', 'Opakovat', 'Dokud', 'Pro každý', 'Opakovat navždy', 'Když', 'Jinak když', 'Jinak', 'Ukončit smyčku', 'Zobrazit', 'Zeptat se a zadat', 'Poznámka:', 'Nastavit', 'Změnit', 'Vrátit výsledek', 'Ignorovat chybu', 'Vytvořit funkci', 'Zavolat funkci'),
    'ro': ('Română (RO)', 'ltr', 'Easco- 2.1', 'Deschide', 'Salvează', 'Șterge', 'Aranjează', 'Caută', 'Funcții ƒ', 'Potrivește', 'Setări', 'Ghid', 'Ieșire', 'Interfață', 'Schimbă blocul', 'Restrânge / Extinde', 'Duplică', 'Șterge blocul', 'Intrare', 'Introdu valoarea:', 'Închide', 'Aplică', 'Temă:', 'Întunecat', 'Luminos', 'Limbă:', 'Precizie zecimală:', 'Limită timp (sec):', 'Fișier .ecm salvat', 'Niciun bloc găsit.', 'Niciun ecran activ.\nAdaugă blocuri Interfață și apasă Rulează (F5).', 'La pornire', 'Repetă', 'Cât timp', 'Pentru fiecare', 'Repetă mereu', 'Dacă', 'Altfel dacă', 'Altfel', 'Ieși din buclă', 'Afișează', 'Întreabă și introdu', 'Notă:', 'Setează', 'Modifică', 'Returnează rezultatul', 'Ignoră eroarea', 'Creează funcție', 'Apelează funcție'),
    'hu': ('Magyar (HU)', 'ltr', 'Easco- 2.1', 'Megnyitás', 'Mentés', 'Törlés', 'Rendezés', 'Keresés', 'Függvények ƒ', 'Illesztés', 'Beállítások', 'Útmutató', 'Kimenet', 'Felület', 'Blokk cseréje', 'Összecsuk / Kinyit', 'Duplikálás', 'Blokk törlése', 'Bemenet', 'Érték megadása:', 'Bezárás', 'Alkalmaz', 'Téma:', 'Sötét', 'Világos', 'Nyelv:', 'Tizedes pontosság:', 'Időkorlát (mp):', '.ecm fájl mentve', 'Nincs találat.', 'Nincs aktív felület.\nAdj hozzá Felület blokkokat és kattints a Futtatásra (F5).', 'Indításkor', 'Ismételd', 'Amíg', 'Minden egyes', 'Ismételd örökké', 'Ha', 'Különben ha', 'Különben', 'Kilépés ciklusból', 'Mutasd', 'Kérdezd és kérd be', 'Megjegyzés:', 'Állítsd be', 'Módosítsd', 'Add vissza az eredményt', 'Hiba figyelmen kívül hagyása', 'Függvény létrehozása', 'Függvény hívása'),
    'el': ('Ελληνικά (EL)', 'ltr', 'Easco- 2.1', 'Άνοιγμα', 'Αποθήκευση', 'Καθαρισμός', 'Τακτοποίηση', 'Αναζήτηση', 'Συναρτήσεις ƒ', 'Προσαρμογή', 'Ρυθμίσεις', 'Οδηγός', 'Έξοδος', 'Διεπαφή', 'Αλλαγή μπλοκ', 'Σύμπτυξη / Ανάπτυξη', 'Διπλότυπο', 'Διαγραφή μπλοκ', 'Είσοδος', 'Εισάγετε τιμή:', 'Κλείσιμο', 'Εφαρμογή', 'Θέμα:', 'Σκούρο', 'Φωτεινό', 'Γλώσσα:', 'Δεκαδική ακρίβεια:', 'Όριο χρόνου (δ):', 'Το αρχείο .ecm αποθηκεύτηκε', 'Δεν βρέθηκε μπλοκ.', 'Δεν υπάρχει ενεργή οθόνη.\nΠροσθέστε μπλοκ Διεπαφής και πατήστε Εκτέλεση (F5).', 'Στην εκτέλεση', 'Επανάληψη', 'Όσο', 'Για κάθε', 'Επανάληψη για πάντα', 'Εάν', 'Αλλιώς εάν', 'Αλλιώς', 'Έξοδος βρόχου', 'Εμφάνιση', 'Ερώτηση & είσοδος', 'Σημείωση:', 'Όρισε', 'Άλλαξε', 'Επιστροφή αποτελέσματος', 'Παράβλεψη σφάλματος', 'Δημιουργία συνάρτησης', 'Κλήση συνάρτησης'),
    'sv': ('Svenska (SV)', 'ltr', 'Easco- 2.1', 'Öppna', 'Spara', 'Rensa', 'Ordna', 'Sök', 'Funktioner ƒ', 'Anpassa', 'Inställningar', 'Guide', 'Utdata', 'Gränssnitt', 'Byt block', 'Fäll ihop / Expandera', 'Duplicera', 'Ta bort block', 'Indata', 'Ange värde:', 'Stäng', 'Tillämpa', 'Tema:', 'Mörkt', 'Ljust', 'Språk:', 'Decimalprecision:', 'Tidsgräns (sek):', '.ecm-fil sparad', 'Inget matchande block.', 'Ingen aktiv skärm.\nLägg till Gränssnittsblock och klicka på Kör (F5).', 'Vid körning', 'Upprepa', 'Medan', 'För varje', 'Upprepa för alltid', 'Om', 'Annars om', 'Annars', 'Avbryt loop', 'Visa', 'Fråga & mata in', 'Anteckning:', 'Sätt', 'Ändra', 'Returnera resultat', 'Ignorera fel', 'Skapa funktion', 'Anropa funktion'),
    'da': ('Dansk (DA)', 'ltr', 'Easco- 2.1', 'Åbn', 'Gem', 'Ryd', 'Ryd op', 'Søg', 'Funktioner ƒ', 'Tilpas', 'Indstillinger', 'Guide', 'Output', 'Grænseflade', 'Skift blok', 'Fold sammen / Udvid', 'Duplikér', 'Slet blok', 'Input', 'Indtast værdi:', 'Luk', 'Anvend', 'Tema:', 'Mørkt', 'Lyst', 'Sprog:', 'Decimalpræcision:', 'Tidsgrænse (sek):', '.ecm-fil gemt', 'Ingen matchende blok.', 'Ingen aktiv skærm.\nTilføj Grænseflade-blokke og klik på Kør (F5).', 'Ved start', 'Gentag', 'Mens', 'For hver', 'Gentag for evigt', 'Hvis', 'Ellers hvis', 'Ellers', 'Forlad løkke', 'Vis', 'Spørg & indtast', 'Note:', 'Sæt', 'Ændr', 'Returnér resultat', 'Ignorer fejl', 'Opret funktion', 'Kald funktion'),
    'no': ('Norsk (NO)', 'ltr', 'Easco- 2.1', 'Åpne', 'Lagre', 'Tøm', 'Rydd', 'Søk', 'Funksjoner ƒ', 'Tilpass', 'Innstillinger', 'Veiledning', 'Utdata', 'Grensesnitt', 'Bytt blokk', 'Slå sammen / Utvid', 'Dupliser', 'Slett blokk', 'Inndata', 'Skriv inn verdi:', 'Lukk', 'Bruk', 'Tema:', 'Mørkt', 'Lyst', 'Språk:', 'Desimalpresisjon:', 'Tidsgrense (sek):', '.ecm-fil lagret', 'Fant ingen blokk.', 'Ingen aktiv skjerm.\nLegg til Grensesnitt-blokker og klikk Kjør (F5).', 'Ved kjøring', 'Gjenta', 'Mens', 'For hver', 'Gjenta for alltid', 'Hvis', 'Ellers hvis', 'Ellers', 'Avslutt løkke', 'Vis', 'Spør & skriv inn', 'Notat:', 'Sett', 'Endre', 'Returner resultat', 'Ignorer feil', 'Opprett funksjon', 'Kall funksjon'),
    'fi': ('Suomi (FI)', 'ltr', 'Easco- 2.1', 'Avaa', 'Tallenna', 'Tyhjennä', 'Järjestä', 'Haku', 'Funktiot ƒ', 'Sovita', 'Asetukset', 'Opas', 'Tuloste', 'Käyttöliittymä', 'Vaihda lohko', 'Pienennä / Laajenna', 'Monista', 'Poista lohko', 'Syöte', 'Syötä arvo:', 'Sulje', 'Käytä', 'Teema:', 'Tumma', 'Vaalea', 'Kieli:', 'Desimaalitarkkuus:', 'Aikaraja (s):', '.ecm-tiedosto tallennettu', 'Lohkoa ei löytynyt.', 'Ei aktiivista näyttöä.\nLisää Käyttöliittymä-lohkoja ja paina Suorita (F5).', 'Suoritettaessa', 'Toista', 'Kunnes', 'Jokainen', 'Toista ikuisesti', 'Jos', 'Muuten jos', 'Muuten', 'Poistu silmukasta', 'Näytä', 'Kysy & syötä', 'Huomio:', 'Aseta', 'Muuta', 'Palauta tulos', 'Ohita virhe', 'Luo funktio', 'Kutsu funktiota'),
    'bg': ('Български (BG)', 'ltr', 'Easco- 2.1', 'Отвори', 'Запази', 'Изчисти', 'Подреди', 'Търси', 'Функции ƒ', 'Напасни', 'Настройки', 'Ръководство', 'Изход', 'Интерфейс', 'Смени блок', 'Свий / Разгъни', 'Дублирай', 'Изтрий блок', 'Вход', 'Въведете стойност:', 'Затвори', 'Приложи', 'Тема:', 'Тъмна', 'Светла', 'Език:', 'Десетична точност:', 'Времеви лимит (сек):', 'Файлът .ecm е запазен', 'Няма намерен блок.', 'Няма активен екран.\nДобавете блокове Интерфейс и натиснете Старт (F5).', 'При старт', 'Повтори', 'Докато', 'За всеки', 'Повтаряй завинаги', 'Ако', 'Иначе ако', 'Иначе', 'Излез от цикъла', 'Покажи', 'Попитай и въведи', 'Бележка:', 'Задай', 'Промени', 'Върни резултат', 'Игнорирай грешка', 'Създай функция', 'Извикай функция'),
    'sr': ('Српски (SR)', 'ltr', 'Easco- 2.1', 'Отвори', 'Сачувај', 'Обриши', 'Среди', 'Претрага', 'Функције ƒ', 'Уклопи', 'Подешавања', 'Водич', 'Излаз', 'Интерфејс', 'Промени блок', 'Скупи / Прошири', 'Умножи', 'Обриши блок', 'Унос', 'Унесите вредност:', 'Затвори', 'Примени', 'Тема:', 'Тамна', 'Светла', 'Језик:', 'Децимална прецизност:', 'Временско ограничење (сек):', '.ecm фајл је сачуван', 'Нема пронађеног блока.', 'Нема активног екрана.\nДодајте блокове Интерфејса и кликните Покрени (F5).', 'При покретању', 'Понови', 'Док', 'За сваки', 'Понављај заувек', 'Ако', 'Иначе ако', 'Иначе', 'Изађи из петље', 'Прикажи', 'Питај и унеси', 'Напомена:', 'Подеси', 'Промени', 'Врати резултат', 'Занемари грешку', 'Направи функцију', 'Позови функцију'),
    'lt': ('Lietuvių (LT)', 'ltr', 'Easco- 2.1', 'Atidaryti', 'Įrašyti', 'Išvalyti', 'Tvarkyti', 'Ieškoti', 'Funkcijos ƒ', 'Priderinti', 'Nustatymai', 'Vadovas', 'Išvestis', 'Sąsaja', 'Keisti bloką', 'Suskleisti / Išskleisti', 'Dubliuoti', 'Šalinti bloką', 'Įvestis', 'Įveskite reikšmę:', 'Užverti', 'Taikyti', 'Tema:', 'Tamsi', 'Šviesi', 'Kalba:', 'Dešimtainis tikslumas:', 'Laiko riba (s):', '.ecm failas išsaugotas', 'Atitinkamas blokas nerastas.', 'Nėra aktyvaus ekrano.\nPridėkite Sąsajos blokų ir spauskite Paleisti (F5).', 'Paleidus', 'Kartoti', 'Kol', 'Kiekvienam', 'Kartoti amžinai', 'Jei', 'Kitu atveju jei', 'Kitu atveju', 'Išeiti iš ciklo', 'Rodyti', 'Paklausti ir įvesti', 'Pastaba:', 'Nustatyti', 'Keisti', 'Grąžinti rezultatą', 'Nepaisyti klaidos', 'Sukurti funkciją', 'Iškviesti funkciją'),
    'lv': ('Latviešu (LV)', 'ltr', 'Easco- 2.1', 'Atvērt', 'Saglabāt', 'Notīrīt', 'Sakārtot', 'Meklēt', 'Funkcijas ƒ', 'Ietilpināt', 'Iestatījumi', 'Rokasgrāmata', 'Izvade', 'Saskarne', 'Mainīt bloku', 'Sakļaut / Izvērst', 'Dublēt', 'Dzēst bloku', 'Ievade', 'Ievadiet vērtību:', 'Aizvērt', 'Lietot', 'Motīvs:', 'Tumšs', 'Gaišs', 'Valoda:', 'Decimālā precizitāte:', 'Laika limits (s):', '.ecm fails saglabāts', 'Bloks nav atrasts.', 'Nav aktīva ekrāna.\nPievienojiet Saskarnes blokus un spiediet Palaist (F5).', 'Palaižot', 'Atkārtot', 'Kamēr', 'Katram', 'Atkārtot mūžīgi', 'Ja', 'Citādi ja', 'Citādi', 'Iziet no cikla', 'Parādīt', 'Jautāt un ievadīt', 'Piezīme:', 'Iestatīt', 'Mainīt', 'Atgriezt rezultātu', 'Ignorēt kļūdu', 'Izveidot funkciju', 'Izsaukt funkciju'),
    'et': ('Eesti (ET)', 'ltr', 'Easco- 2.1', 'Ava', 'Salvesta', 'Tühjenda', 'Korrasta', 'Otsi', 'Funktsioonid ƒ', 'Sobita', 'Seaded', 'Juhend', 'Väljund', 'Liides', 'Vaheta plokki', 'Ahenda / Laienda', 'Klooni', 'Kustuta plokk', 'Sisend', 'Sisesta väärtus:', 'Sulge', 'Rakenda', 'Teema:', 'Tume', 'Hele', 'Keel:', 'Kümnendtäpsus:', 'Ajalimiit (s):', '.ecm fail salvestatud', 'Sobivat plokki ei leitud.', 'Aktiivset ekraani pole.\nLisa Liidese plokke ja klõpsa Käivita (F5).', 'Käivitamisel', 'Korda', 'Kuni', 'Iga', 'Korda igavesti', 'Kui', 'Muidu kui', 'Muidu', 'Välju tsüklist', 'Näita', 'Küsi ja sisesta', 'Märkus:', 'Määra', 'Muuda', 'Tagasta tulemus', 'Eira viga', 'Loo funktsioon', 'Kutsu funktsioon'),
    'sw': ('Kiswahili (SW)', 'ltr', 'Easco- 2.1', 'Fungua', 'Hifadhi', 'Futa', 'Panga', 'Tafuta', 'Vifunganishi ƒ', 'Toshea', 'Mipangilio', 'Mwongozo', 'Toleo', 'Kiolesura', 'Badili kitalu', 'Kunja / Panua', 'Nakili', 'Futa kitalu', 'Ingizo', 'Weka thamani:', 'Funga', 'Tumia', 'Mandhari:', 'Giza', 'Mwanga', 'Lugha:', 'Usahihi wa desimali:', 'Kikomo cha muda (sek):', 'Faili ya .ecm imehifadhiwa', 'Hakuna kitalu kilichopatikana.', 'Hakuna skrini inayotumika.\nOngeza vitalu vya Kiolesura na ubofye Endesha (F5).', 'Ikibonyezwa endesha', 'Rudia', 'Wakati', 'Kwa kila', 'Rudia milele', 'Ikiwa', 'Vinginevyo ikiwa', 'Vinginevyo', 'Toka kitanzi', 'Onyesha', 'Uliza na ingiza', 'Dokezo:', 'Weka', 'Badili', 'Rudisha matokeo', 'Puuza hitilafu', 'Unda kitendakazi', 'Ita kitendakazi'),
}



def load_studio_config():
    cfg = {"lang": "vi", "theme": "dark", "precision": 28, "time_limit": 10.0}
    try:
        if _os.path.exists(CONFIG_PATH):
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                if data.get("lang") in LANG_40:
                    cfg["lang"] = data["lang"]
                if data.get("theme") in ("dark", "light"):
                    cfg["theme"] = data["theme"]
                if isinstance(data.get("precision"), int) and data["precision"] >= 1:
                    cfg["precision"] = data["precision"]
                if isinstance(data.get("time_limit"), (int, float)) and data["time_limit"] > 0:
                    cfg["time_limit"] = float(data["time_limit"])
    except Exception:
        pass
    return cfg


def save_studio_config(cfg):
    try:
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def get_lang_pack(code):
    row = LANG_40.get(code, LANG_40["en"])
    keys = [
        "native", "dir", "title", "open", "save", "clear", "tidy", "search",
        "fn_menu", "fit", "setting", "guide", "tab_out", "tab_gui",
        "ctx_switch", "ctx_collapse", "ctx_dup", "ctx_del",
        "input_title", "input_prompt", "close", "apply",
        "theme_lbl", "dark_lbl", "light_lbl", "lang_lbl",
        "prec_lbl", "tle_lbl", "saved_msg", "not_found", "gui_ph",
        "b_start", "b_repeat", "b_while", "b_for", "b_forever",
        "b_if", "b_elif", "b_else", "b_break", "b_print", "b_input",
        "b_comment", "b_set", "b_change", "b_return", "b_skip", "b_fn", "b_call",
    ]
    return dict(zip(keys, row))


THEMES = {
    "dark": {
        "top_bg": "#141821",
        "btn_bg": "#212836",
        "btn_fg": "#f1f5f9",
        "rail_bg": "#131720",
        "rail_fg": "#94a3b8",
        "rail_act": "#232c3d",
        "pal_bg": "#171c26",
        "canvas_bg": "#0f131a",
        "dot": "#1e2636",
        "shadow": "#07090d",
        "panel_bg": "#141821",
        "tab_idle": "#1e2533",
        "tab_idle_fg": "#cbd5e1",
        "tab_act": "#2563eb",
        "tab_act_fg": "#ffffff",
        "out_bg": "#0b0f15",
        "out_fg": "#f1f5f9",
        "dlg_bg": "#161b24",
        "dlg_fg": "#f1f5f9",
        "entry_bg": "#0d1117",
        "entry_fg": "#ffffff",
    },
    "light": {
        "top_bg": "#e2e8f0",
        "btn_bg": "#f8fafc",
        "btn_fg": "#0f172a",
        "rail_bg": "#f1f5f9",
        "rail_fg": "#334155",
        "rail_act": "#dbeafe",
        "pal_bg": "#f8fafc",
        "canvas_bg": "#f1f5f9",
        "dot": "#cbd5e1",
        "shadow": "#94a3b8",
        "panel_bg": "#e2e8f0",
        "tab_idle": "#cbd5e1",
        "tab_idle_fg": "#0f172a",
        "tab_act": "#2563eb",
        "tab_act_fg": "#ffffff",
        "out_bg": "#ffffff",
        "out_fg": "#0f172a",
        "dlg_bg": "#f8fafc",
        "dlg_fg": "#0f172a",
        "entry_bg": "#ffffff",
        "entry_fg": "#0f172a",
    },
}

# Dịch sạch toàn bộ 8 danh mục cho các ngôn ngữ
CAT_FRIENDLY = {
    "vi": {"control": "Điều khiển", "display": "Hiển thị", "var_math": "Biến & Toán", "array_str": "Danh sách", "func_err": "Hàm & Lỗi", "gui": "Giao diện", "sound_ctrl": "Phím & Âm", "time_os": "Thời gian & Tệp"},
    "en": {"control": "Control", "display": "Display", "var_math": "Vars & Math", "array_str": "Lists", "func_err": "Functions", "gui": "Interface", "sound_ctrl": "Keys & Sound", "time_os": "Time & Files"},
    "ar": {"control": "التحكم", "display": "العرض", "var_math": "المتغيرات والرياضيات", "array_str": "القوائم", "func_err": "الدوال والأخطاء", "gui": "الواجهة", "sound_ctrl": "المفاتيح والصوت", "time_os": "الوقت والملفات"},
    "zh": {"control": "控制", "display": "显示", "var_math": "变量与数学", "array_str": "列表", "func_err": "函数与错误", "gui": "界面", "sound_ctrl": "按键与声音", "time_os": "时间与文件"},
    "ru": {"control": "Управление", "display": "Экран", "var_math": "Переменные", "array_str": "Списки", "func_err": "Функции", "gui": "Интерфейс", "sound_ctrl": "Клавиши и звук", "time_os": "Время и файлы"},
    "ja": {"control": "制御", "display": "表示", "var_math": "変数と数学", "array_str": "リスト", "func_err": "関数とエラー", "gui": "画面", "sound_ctrl": "キーと音", "time_os": "時間とファイル"},
    "ko": {"control": "제어", "display": "표시", "var_math": "변수와 수학", "array_str": "목록", "func_err": "함수와 오류", "gui": "화면", "sound_ctrl": "키와 소리", "time_os": "시간과 파일"},
    "fr": {"control": "Contrôle", "display": "Affichage", "var_math": "Variables & Maths", "array_str": "Listes", "func_err": "Fonctions", "gui": "Interface", "sound_ctrl": "Touches & Son", "time_os": "Temps & Fichiers"},
    "de": {"control": "Steuerung", "display": "Anzeige", "var_math": "Variablen & Mathe", "array_str": "Listen", "func_err": "Funktionen", "gui": "Oberfläche", "sound_ctrl": "Tasten & Ton", "time_os": "Zeit & Dateien"},
    "es": {"control": "Control", "display": "Mostrar", "var_math": "Variables y Mate", "array_str": "Listas", "func_err": "Funciones", "gui": "Interfaz", "sound_ctrl": "Teclas y Sonido", "time_os": "Tiempo y Archivos"},
    "fa": {"control": "کنترل", "display": "نمایش", "var_math": "متغیرها و ریاضی", "array_str": "فهرست‌ها", "func_err": "توابع و خطا", "gui": "رابط کاربری", "sound_ctrl": "کلید و صدا", "time_os": "زمان و فایل"},
    "ur": {"control": "کنٹرول", "display": "ڈسپلے", "var_math": "متغیرات اور ریاضی", "array_str": "فہرستیں", "func_err": "فنکشنز", "gui": "انٹرفیس", "sound_ctrl": "کیز اور آواز", "time_os": "وقت اور فائلیں"},
    "he": {"control": "בקרה", "display": "תצוגה", "var_math": "משתנים ומתמטיקה", "array_str": "רשימות", "func_err": "פונקציות", "gui": "ממשק", "sound_ctrl": "מקשים וצליל", "time_os": "זמן וקבצים"},
}

CATEGORIES = [
    ("control", "#d97706"),
    ("display", "#2563eb"),
    ("var_math", "#0891b2"),
    ("array_str", "#ea580c"),
    ("func_err", "#db2777"),
    ("gui", "#8b5cf6"),
    ("sound_ctrl", "#0d9488"),
    ("time_os", "#059669"),
]

# Từ điển dịch sạch các nhãn câu lệnh cho các ngôn ngữ (đặc biệt AR, ZH, RU, JA, KO, FR, DE, ES, FA, UR, HE + fallback tự nhiên)
PHRASE_PACKS = {
    "ar": {
        "times_unit": "مرة", "in_list": "في", "then": "فإن",
        "show": "اعرض", "ask": "اسأل", "save_to": "واحفظ في", "note": "ملاحظة:",
        "set_var": "اجعل المتغير", "equals": "يساوي", "calc": "احسب",
        "round": "قرّب", "step": "بمضاعف", "mode": "بنمط",
        "convert": "حوّل", "to_type": "إلى", "prec": "دقة الأرقام العشرية", "digits": "خانة",
        "create_list": "أنشئ قائمة", "with_items": "تضم",
        "add_item": "أضف", "to_end_list": "إلى نهاية القائمة",
        "del_item": "احذف العنصر رقم", "from_list": "من القائمة",
        "set_item": "استبدل العنصر رقم", "of_list": "في القائمة", "with_val": "بـ",
        "calc_stat": "احسب", "of_list_stat": "للقائمة",
        "sort_list": "رتّب تصاعدياً القائمة",
        "create_fn": "أنشئ دالة", "with_params": "بمعاملات",
        "run_fn": "شغّل الدالة", "with_args": "بقيم",
        "return_res": "أرجع النتيجة", "skip_err": "تجاهل الخطأ",
        "open_win": "افتح نافذة", "title": "بعنوان", "width": "عرض", "height": "ارتفاع",
        "add_txt": "أضف نص", "size": "بحجم", "on_win": "على",
        "add_btn": "أضف زر", "on_click": "عند النقر شغّل",
        "create_cv": "أنشئ لوحة رسم", "bg_col": "بلون خلفية",
        "clear_cv": "امسح لوحة الرسم",
        "draw_rect": "ارسم مستطيلاً على", "from_pt": "من", "to_pt": "إلى", "color": "بلون",
        "draw_oval": "ارسم شكلاً بيضاوياً على",
        "draw_lbl": "اكتب نص", "at_pt": "عند",
        "after_ms": "بعد", "ms_run": "مللي ثانية شغّل",
        "show_dlg": "أظهر مربع", "msg": "الرسالة",
        "ask_dlg": "نافذة حوار", "question": "السؤال",
        "on_key_p": "عند الضغط على مفتاح", "then_run": "شغّل",
        "on_key_r": "عند إفلات مفتاح",
        "beep": "أصدر صوت تنبيه بتردد", "hz_for": "هرتز لمدة", "ms_times": "مللي ثانية عدد",
        "play_note": "اعزف نغمة", "for_ms": "لمدة",
        "play_wav": "شغّل ملف الصوت", "stop_snd": "أوقف كل الأصوات",
        "tm_start": "ابدأ ساعة الإيقاف", "tm_wait": "انتظر", "seconds": "ثانية",
        "get_tm": "احصل على", "mk_dir": "أنشئ مجلد", "get_os": "احصل على", "path": "المسار",
    },
    "en": {
        "times_unit": "times", "in_list": "in", "then": "then",
        "show": "Show", "ask": "Ask", "save_to": "and save to", "note": "Note:",
        "set_var": "Set variable", "equals": "to", "calc": "Calculate",
        "round": "Round", "step": "by step", "mode": "mode",
        "convert": "Convert", "to_type": "to", "prec": "Set decimal precision to", "digits": "digits",
        "create_list": "Create list", "with_items": "with",
        "add_item": "Add", "to_end_list": "to end of list",
        "del_item": "Remove item", "from_list": "from list",
        "set_item": "Replace item", "of_list": "in list", "with_val": "with",
        "calc_stat": "Calculate", "of_list_stat": "of list",
        "sort_list": "Sort ascending list",
        "create_fn": "Create function", "with_params": "with parameters",
        "run_fn": "Run function", "with_args": "with values",
        "return_res": "Return result", "skip_err": "Ignore error",
        "open_win": "Open window", "title": "title", "width": "width", "height": "height",
        "add_txt": "Add text", "size": "size", "on_win": "to",
        "add_btn": "Add button", "on_click": "when clicked run",
        "create_cv": "Create canvas", "bg_col": "background",
        "clear_cv": "Clear canvas",
        "draw_rect": "Draw rectangle on", "from_pt": "from", "to_pt": "to", "color": "color",
        "draw_oval": "Draw oval on",
        "draw_lbl": "Write text", "at_pt": "at",
        "after_ms": "After", "ms_run": "ms run",
        "show_dlg": "Show", "msg": "message",
        "ask_dlg": "Dialog", "question": "question",
        "on_key_p": "When key", "then_run": "pressed run",
        "on_key_r": "When key",
        "beep": "Beep frequency", "hz_for": "Hz for", "ms_times": "ms repeat",
        "play_note": "Play note", "for_ms": "for",
        "play_wav": "Play audio file", "stop_snd": "Stop all sounds",
        "tm_start": "Start stopwatch", "tm_wait": "Wait", "seconds": "seconds",
        "get_tm": "Get", "mk_dir": "Create folder", "get_os": "Get", "path": "path",
    },
}

MATH_OPS_SPEC = {
    "vi": [("cộng", "+"), ("trừ", "-"), ("nhân", "*"), ("chia", "/"), ("lũy thừa", "^"), ("căn bậc", "root"), ("chia lấy dư", "%")],
    "en": [("plus", "+"), ("minus", "-"), ("times", "*"), ("divided by", "/"), ("to the power of", "^"), ("root of degree", "root"), ("modulo", "%")],
    "ar": [("زائد (+)", "+"), ("ناقص (−)", "-"), ("ضرب (×)", "*"), ("قسمة (÷)", "/"), ("أس (^)", "^"), ("جذر من الدرجة (√)", "root"), ("باقي القسمة (%)", "%")],
    "zh": [("加 (+)", "+"), ("减 (−)", "-"), ("乘 (×)", "*"), ("除 (÷)", "/"), ("次方 (^)", "^"), ("开方根 (√)", "root"), ("取余 (%)", "%")],
    "ru": [("плюс (+)", "+"), ("минус (−)", "-"), ("умножить (×)", "*"), ("разделить (÷)", "/"), ("в степени (^)", "^"), ("корень степени (√)", "root"), ("остаток (%)", "%")],
    "ja": [("足す (+)", "+"), ("引く (−)", "-"), ("掛ける (×)", "*"), ("割る (÷)", "/"), ("累乗 (^)", "^"), ("乗根 (√)", "root"), ("余り (%)", "%")],
    "ko": [("더하기 (+)", "+"), ("빼기 (−)", "-"), ("곱하기 (×)", "*"), ("나누기 (÷)", "/"), ("거듭제곱 (^)", "^"), ("제곱근 (√)", "root"), ("나머지 (%)", "%")],
    "fr": [("plus (+)", "+"), ("moins (−)", "-"), ("fois (×)", "*"), ("divisé par (÷)", "/"), ("puissance (^)", "^"), ("racine d'ordre (√)", "root"), ("modulo (%)", "%")],
    "de": [("plus (+)", "+"), ("minus (−)", "-"), ("mal (×)", "*"), ("geteilt durch (÷)", "/"), ("hoch (^)", "^"), ("Wurzel Grad (√)", "root"), ("Modulo (%)", "%")],
    "es": [("más (+)", "+"), ("menos (−)", "-"), ("por (×)", "*"), ("dividido por (÷)", "/"), ("elevado a (^)", "^"), ("raíz de grado (√)", "root"), ("módulo (%)", "%")],
}

ROUND_MODES_SPEC = {
    "vi": [("gần nhất", "nearest"), ("lên", "up"), ("xuống", "down")],
    "en": [("nearest", "nearest"), ("up", "up"), ("down", "down")],
    "ar": [("الأقرب", "nearest"), ("لأعلى", "up"), ("لأسفل", "down")],
    "zh": [("四舍五入", "nearest"), ("向上取整", "up"), ("向下取整", "down")],
    "ru": [("ближайшее", "nearest"), ("вверх", "up"), ("вниз", "down")],
}

STAT_OPS_SPEC = {
    "vi": [("trung bình cộng", "avg"), ("giá trị nhỏ nhất", "min"), ("giá trị lớn nhất", "max"), ("số phần tử", "len")],
    "en": [("average", "avg"), ("minimum", "min"), ("maximum", "max"), ("item count", "len")],
    "ar": [("المتوسط الحسابي", "avg"), ("أصغر قيمة", "min"), ("أكبر قيمة", "max"), ("عدد العناصر", "len")],
    "zh": [("平均值", "avg"), ("最小值", "min"), ("最大值", "max"), ("元素个数", "len")],
    "ru": [("среднее", "avg"), ("минимум", "min"), ("максимум", "max"), ("количество", "len")],
}

CAST_OPS_SPEC = {
    "vi": [("số nguyên", "int"), ("số thập phân chuẩn", "decimal"), ("số thực nhanh", "float"), ("văn bản", "str")],
    "en": [("integer", "int"), ("exact decimal", "decimal"), ("fast float", "float"), ("text", "str")],
    "ar": [("عدد صحيح", "int"), ("عدد عشري دقيق", "decimal"), ("عدد عشري سريع", "float"), ("نص", "str")],
    "zh": [("整数", "int"), ("精确小数", "decimal"), ("浮点数", "float"), ("文本", "str")],
    "ru": [("целое число", "int"), ("точное десятичное", "decimal"), ("дробное", "float"), ("текст", "str")],
}

DIALOG_OPS_SPEC = {
    "vi": [("thông báo", "alert"), ("cảnh báo", "warning"), ("báo lỗi", "error")],
    "en": [("info alert", "alert"), ("warning", "warning"), ("error", "error")],
    "ar": [("إشعار", "alert"), ("تحذير", "warning"), ("رسالة خطأ", "error")],
    "zh": [("提示框", "alert"), ("警告框", "warning"), ("错误框", "error")],
    "ru": [("уведомление", "alert"), ("предупреждение", "warning"), ("ошибка", "error")],
}

ASK_OPS_SPEC = {
    "vi": [("nhập chữ", "prompt"), ("hỏi Có/Không", "confirm")],
    "en": [("ask text", "prompt"), ("ask Yes/No", "confirm")],
    "ar": [("إدخال نص", "prompt"), ("سؤال نعم/لا", "confirm")],
    "zh": [("输入文本", "prompt"), ("询问是/否", "confirm")],
    "ru": [("ввод текста", "prompt"), ("вопрос Да/Нет", "confirm")],
}

TIME_OPS_SPEC = {
    "vi": [("thời gian đã trôi qua", "elapsed"), ("đồng hồ hệ thống", "now")],
    "en": [("elapsed seconds", "elapsed"), ("system clock", "now")],
    "ar": [("الوقت المنقضي", "elapsed"), ("ساعة النظام", "now")],
    "zh": [("已过时间", "elapsed"), ("系统时钟", "now")],
    "ru": [("прошедшее время", "elapsed"), ("системные часы", "now")],
}

OS_OPS_SPEC = {
    "vi": [("danh sách tệp trong", "list"), ("kiểm tra tồn tại", "exists"), ("thư mục hiện tại", "cwd"), ("tên hệ điều hành", "name")],
    "en": [("list files in", "list"), ("check exists", "exists"), ("current folder", "cwd"), ("system name", "name")],
    "ar": [("قائمة الملفات في", "list"), ("التحقق من الوجود", "exists"), ("المجلد الحالي", "cwd"), ("اسم النظام", "name")],
    "zh": [("文件列表", "list"), ("检查是否存在", "exists"), ("当前目录", "cwd"), ("操作系统名称", "name")],
    "ru": [("список файлов в", "list"), ("проверить наличие", "exists"), ("текущая папка", "cwd"), ("имя ОС", "name")],
}

ALL_SPEC_DICTS = {
    ("var_op_calc", "op"): MATH_OPS_SPEC,
    ("round_step", "mode"): ROUND_MODES_SPEC,
    ("arr_stat", "fn"): STAT_OPS_SPEC,
    ("cast_var", "fn"): CAST_OPS_SPEC,
    ("gui_dialog", "kind"): DIALOG_OPS_SPEC,
    ("gui_ask", "kind"): ASK_OPS_SPEC,
    ("time_get", "fn"): TIME_OPS_SPEC,
    ("os_get", "fn"): OS_OPS_SPEC,
}


def _spec_for_lang(spec_dict, lang_code):
    return spec_dict.get(lang_code, spec_dict["en"])


def _op_code_from_label(label, spec_dict, default_code):
    low = str(label).strip().lower()
    for lang_list in spec_dict.values():
        for lbl, code in lang_list:
            if low == lbl.lower() or low == code.lower():
                return code
    return default_code


def _op_label_from_code(code, spec_dict, lang_code):
    lst = _spec_for_lang(spec_dict, lang_code)
    for lbl, c in lst:
        if c == code:
            return lbl
    return lst[0][0]


def _dropdown_choices_for(blk_key, field_name, lang_code):
    spec_dict = ALL_SPEC_DICTS.get((blk_key, field_name))
    if spec_dict is not None:
        return [x[0] for x in _spec_for_lang(spec_dict, lang_code)]
    if blk_key in ("ctrl_key", "ctrl_release") and field_name == "key":
        return ['"left"', '"right"', '"up"', '"down"', '"space"', '"enter"']
    if blk_key == "sound_note" and field_name == "note":
        return ['"C4"', '"D4"', '"E4"', '"F4"', '"G4"', '"A4"', '"B4"', '"C5"']
    return None


def build_block_catalog(lang_code):
    lp = get_lang_pack(lang_code)
    is_vi = (lang_code == "vi")
    op_default = _spec_for_lang(MATH_OPS_SPEC, lang_code)[0][0]
    round_default = _spec_for_lang(ROUND_MODES_SPEC, lang_code)[1][0]
    stat_default = _spec_for_lang(STAT_OPS_SPEC, lang_code)[0][0]
    cast_default = _spec_for_lang(CAST_OPS_SPEC, lang_code)[0][0]
    dlg_default = _spec_for_lang(DIALOG_OPS_SPEC, lang_code)[0][0]
    ask_default = _spec_for_lang(ASK_OPS_SPEC, lang_code)[0][0]
    time_default = _spec_for_lang(TIME_OPS_SPEC, lang_code)[0][0]
    os_default = _spec_for_lang(OS_OPS_SPEC, lang_code)[0][0]

    if is_vi:
        return [
            {"key": "when_start", "cat": "control", "icon": "flag", "color": "#f59e0b", "shape": "hat", "parts": [lp["b_start"]], "defaults": {}},
            {"key": "repeat", "cat": "control", "icon": "repeat", "color": "#d97706", "shape": "c_block", "parts": ["Lặp lại ", ("count", "5"), " lần"], "defaults": {"count": "5"}},
            {"key": "while", "cat": "control", "icon": "while", "color": "#d97706", "shape": "c_block", "parts": ["Lặp trong khi ", ("cond", "x < 10")], "defaults": {"cond": "x < 10"}},
            {"key": "for_in", "cat": "control", "icon": "for", "color": "#d97706", "shape": "c_block", "parts": ["Với mỗi ", ("var", "x"), " trong ", ("iter", "range(5)")], "defaults": {"var": "x", "iter": "range(5)"}},
            {"key": "forever", "cat": "control", "icon": "forever", "color": "#b45309", "shape": "c_block", "parts": ["Lặp mãi mãi"], "defaults": {}},
            {"key": "if", "cat": "control", "icon": "branch", "color": "#7c3aed", "shape": "c_block", "parts": ["Nếu ", ("cond", "x > 5"), " thì"], "defaults": {"cond": "x > 5"}},
            {"key": "else_if", "cat": "control", "icon": "branch", "color": "#7c3aed", "shape": "c_block", "parts": ["Nếu không thì khi ", ("cond", "x == 5"), " thì"], "defaults": {"cond": "x == 5"}},
            {"key": "else", "cat": "control", "icon": "branch", "color": "#7c3aed", "shape": "c_block", "parts": ["Ngược lại thì"], "defaults": {}},
            {"key": "break", "cat": "control", "icon": "stop", "color": "#b45309", "shape": "stack", "parts": ["Thoát khỏi vòng lặp"], "defaults": {}},

            {"key": "print", "cat": "display", "icon": "eye", "color": "#2563eb", "shape": "stack", "parts": ["Hiển thị ", ("val", '"Xin chào Easco- 2.1"')], "defaults": {"val": '"Xin chào Easco- 2.1"'}},
            {"key": "input_var", "cat": "display", "icon": "ask", "color": "#1d4ed8", "shape": "stack", "parts": ["Hỏi ", ("prompt", '"Nhập giá trị:"'), " rồi lưu vào ", ("var", "x")], "defaults": {"var": "x", "prompt": '"Nhập giá trị:"'}},
            {"key": "comment", "cat": "display", "icon": "note", "color": "#475569", "shape": "stack", "parts": ["Ghi chú: ", ("text", "...")], "defaults": {"text": "..."}},

            {"key": "set_var", "cat": "var_math", "icon": "var", "color": "#0891b2", "shape": "stack", "parts": ["Đặt biến ", ("var", "x"), " bằng ", ("val", "10")], "defaults": {"var": "x", "val": "10"}},
            {"key": "var_op_calc", "cat": "var_math", "icon": "math", "color": "#0284c7", "shape": "stack", "parts": ["Tính ", ("var", "x"), " ", ("op", op_default), " ", ("val", "5")], "defaults": {"var": "x", "op": op_default, "val": "5"}},
            {"key": "round_step", "cat": "var_math", "icon": "round", "color": "#0e7490", "shape": "stack", "parts": ["Làm tròn ", ("val", "1000.4"), " theo bội số ", ("step", "5"), " kiểu ", ("mode", round_default), " lưu vào ", ("var", "kq")], "defaults": {"var": "kq", "step": "5", "val": "1000.4", "mode": round_default}},
            {"key": "cast_var", "cat": "var_math", "icon": "cast", "color": "#0284c7", "shape": "stack", "parts": ["Đổi ", ("val", "x"), " thành ", ("fn", cast_default), " lưu vào ", ("var", "y")], "defaults": {"var": "y", "fn": cast_default, "val": "x"}},
            {"key": "set_prec", "cat": "var_math", "icon": "prec", "color": "#0e7490", "shape": "stack", "parts": ["Đặt độ chính xác số thập phân là ", ("prec", "28"), " chữ số"], "defaults": {"prec": "28"}},

            {"key": "arr_create", "cat": "array_str", "icon": "list", "color": "#ea580c", "shape": "stack", "parts": ["Tạo danh sách ", ("var", "a"), " gồm ", ("items", "1, 2, 5, 3")], "defaults": {"var": "a", "items": "1, 2, 5, 3"}},
            {"key": "arr_add", "cat": "array_str", "icon": "list_add", "color": "#ea580c", "shape": "stack", "parts": ["Thêm ", ("item", "99"), " vào cuối danh sách ", ("var", "a")], "defaults": {"var": "a", "item": "99"}},
            {"key": "arr_del", "cat": "array_str", "icon": "list_del", "color": "#ea580c", "shape": "stack", "parts": ["Xóa mục thứ ", ("target", "0"), " khỏi danh sách ", ("var", "a")], "defaults": {"var": "a", "target": "0"}},
            {"key": "arr_set_idx", "cat": "array_str", "icon": "list_edit", "color": "#ea580c", "shape": "stack", "parts": ["Thay mục thứ ", ("idx", "0"), " của danh sách ", ("var", "a"), " thành ", ("val", "99")], "defaults": {"var": "a", "idx": "0", "val": "99"}},
            {"key": "arr_stat", "cat": "array_str", "icon": "stat", "color": "#c2410c", "shape": "stack", "parts": ["Tính ", ("fn", stat_default), " của danh sách ", ("args", "a"), " lưu vào ", ("var", "kq")], "defaults": {"var": "kq", "fn": stat_default, "args": "a"}},
            {"key": "arr_arrange_set", "cat": "array_str", "icon": "sort", "color": "#c2410c", "shape": "stack", "parts": ["Sắp xếp tăng dần danh sách ", ("arr", "a"), " lưu vào ", ("var", "b")], "defaults": {"var": "b", "arr": "a"}},

            {"key": "define_fn", "cat": "func_err", "icon": "func", "color": "#db2777", "shape": "c_block", "parts": ["Tạo hàm ", ("name", "tinh_tong"), " với tham số ", ("params", "x, y")], "defaults": {"name": "tinh_tong", "params": "x, y"}},
            {"key": "call_fn", "cat": "func_err", "icon": "play", "color": "#db2777", "shape": "stack", "parts": ["Chạy hàm ", ("name", "tinh_tong"), " với giá trị ", ("args", "3, 4")], "defaults": {"name": "tinh_tong", "args": "3, 4"}},
            {"key": "set_call_fn", "cat": "func_err", "icon": "play", "color": "#be185d", "shape": "stack", "parts": ["Chạy hàm ", ("name", "tinh_tong"), " với ", ("args", "3, 4"), " lưu vào ", ("var", "kq")], "defaults": {"var": "kq", "name": "tinh_tong", "args": "3, 4"}},
            {"key": "return_val", "cat": "func_err", "icon": "ret", "color": "#be185d", "shape": "stack", "parts": ["Trả về kết quả ", ("val", "x + y")], "defaults": {"val": "x + y"}},
            {"key": "skip_err", "cat": "func_err", "icon": "shield", "color": "#dc2626", "shape": "stack", "parts": ["Bỏ qua lỗi loại ", ("err", "TLE")], "defaults": {"err": "TLE"}},

            {"key": "gui_window_var", "cat": "gui", "icon": "win", "color": "#7c3aed", "shape": "stack", "parts": ["Mở cửa sổ ", ("var", "win"), " tiêu đề ", ("title", '"Ứng dụng"'), " rộng ", ("w", "360"), " cao ", ("h", "300")], "defaults": {"var": "win", "title": '"Ứng dụng"', "w": "360", "h": "300"}},
            {"key": "gui_win_text", "cat": "gui", "icon": "text", "color": "#6d28d9", "shape": "stack", "parts": ["Thêm chữ ", ("content", '"Xin chào"'), " cỡ ", ("size", "12"), " lên ", ("var", "win")], "defaults": {"var": "win", "content": '"Xin chào"', "size": "12"}},
            {"key": "gui_win_button", "cat": "gui", "icon": "btn", "color": "#6d28d9", "shape": "stack", "parts": ["Thêm nút bấm ", ("label", '"Bấm vào"'), " khi bấm gọi ", ("fn", "xu_ly"), " lên ", ("var", "win")], "defaults": {"var": "win", "label": '"Bấm vào"', "fn": "xu_ly"}},
            {"key": "gui_canvas", "cat": "gui", "icon": "canvas", "color": "#7c3aed", "shape": "stack", "parts": ["Tạo bảng vẽ ", ("var", "board"), " rộng ", ("w", "340"), " cao ", ("h", "400"), " màu nền ", ("bg", '"#181b22"')], "defaults": {"var": "board", "w": "340", "h": "400", "bg": '"#181b22"'}},
            {"key": "gui_clear", "cat": "gui", "icon": "broom", "color": "#6d28d9", "shape": "stack", "parts": ["Xóa sạch bảng vẽ ", ("var", "board")], "defaults": {"var": "board"}},
            {"key": "gui_rect", "cat": "gui", "icon": "rect", "color": "#6d28d9", "shape": "stack", "parts": ["Vẽ hình chữ nhật trên ", ("var", "board"), " từ (", ("x1", "40"), ",", ("y1", "40"), ") đến (", ("x2", "140"), ",", ("y2", "110"), ") màu ", ("fill", '"#06b6d4"')], "defaults": {"var": "board", "x1": "40", "y1": "40", "x2": "140", "y2": "110", "fill": '"#06b6d4"', "outline": '""'}},
            {"key": "gui_oval", "cat": "gui", "icon": "oval", "color": "#6d28d9", "shape": "stack", "parts": ["Vẽ hình tròn/elip trên ", ("var", "board"), " từ (", ("x1", "160"), ",", ("y1", "60"), ") đến (", ("x2", "230"), ",", ("y2", "130"), ") màu ", ("fill", '"#facc15"')], "defaults": {"var": "board", "x1": "160", "y1": "60", "x2": "230", "y2": "130", "fill": '"#facc15"', "outline": '""'}},
            {"key": "gui_label", "cat": "gui", "icon": "text", "color": "#6d28d9", "shape": "stack", "parts": ["Viết chữ ", ("text", '"Easco- 2.1"'), " tại (", ("x", "170"), ",", ("y", "25"), ") trên ", ("var", "board"), " màu ", ("fill", '"#ffffff"'), " cỡ ", ("size", "13")], "defaults": {"var": "board", "x": "170", "y": "25", "text": '"Easco- 2.1"', "fill": '"#ffffff"', "size": "13"}},
            {"key": "gui_after", "cat": "gui", "icon": "timer", "color": "#5b21b6", "shape": "stack", "parts": ["Sau ", ("ms", "30"), " mili-giây tự động gọi ", ("fn", "vong_lap"), " trên ", ("var", "board")], "defaults": {"var": "board", "ms": "30", "fn": "vong_lap"}},
            {"key": "gui_dialog", "cat": "gui", "icon": "msg", "color": "#5b21b6", "shape": "stack", "parts": ["Hiện hộp ", ("kind", dlg_default), " tiêu đề ", ("title", '"Easco- 2.1"'), " nội dung ", ("msg", '"Hoàn tất"')], "defaults": {"kind": dlg_default, "title": '"Easco- 2.1"', "msg": '"Hoàn tất"'}},
            {"key": "gui_ask", "cat": "gui", "icon": "ask", "color": "#5b21b6", "shape": "stack", "parts": ["Hộp thoại ", ("kind", ask_default), " tiêu đề ", ("title", '"Hỏi"'), " câu hỏi ", ("msg", '"Bạn tên gì?"'), " lưu vào ", ("var", "ans")], "defaults": {"var": "ans", "kind": ask_default, "title": '"Hỏi"', "msg": '"Bạn tên gì?"'}},

            {"key": "ctrl_key", "cat": "sound_ctrl", "icon": "key", "color": "#0d9488", "shape": "stack", "parts": ["Khi nhấn phím ", ("key", '"left"'), " thì chạy ", ("fn", "di_chuyen")], "defaults": {"key": '"left"', "fn": "di_chuyen"}},
            {"key": "ctrl_release", "cat": "sound_ctrl", "icon": "key", "color": "#0d9488", "shape": "stack", "parts": ["Khi thả phím ", ("key", '"left"'), " thì chạy ", ("fn", "dung_lai")], "defaults": {"key": '"left"', "fn": "dung_lai"}},
            {"key": "sound_beep", "cat": "sound_ctrl", "icon": "sound", "color": "#0f766e", "shape": "stack", "parts": ["Phát tiếng bíp tần số ", ("freq", "800"), " Hz trong ", ("ms", "200"), " ms lặp ", ("times", "1"), " lần"], "defaults": {"freq": "800", "ms": "200", "times": "1"}},
            {"key": "sound_note", "cat": "sound_ctrl", "icon": "note_mus", "color": "#0f766e", "shape": "stack", "parts": ["Đánh nốt nhạc ", ("note", '"C5"'), " trong ", ("ms", "150"), " ms"], "defaults": {"note": '"C5"', "ms": "150"}},
            {"key": "sound_play", "cat": "sound_ctrl", "icon": "play", "color": "#115e59", "shape": "stack", "parts": ["Phát tệp âm thanh ", ("path", '"am_thanh.wav"')], "defaults": {"path": '"am_thanh.wav"'}},
            {"key": "sound_stop", "cat": "sound_ctrl", "icon": "stop", "color": "#115e59", "shape": "stack", "parts": ["Dừng phát âm thanh"], "defaults": {}},

            {"key": "time_start", "cat": "time_os", "icon": "clock", "color": "#059669", "shape": "stack", "parts": ["Bắt đầu bấm giờ"], "defaults": {}},
            {"key": "time_sleep", "cat": "time_os", "icon": "hourglass", "color": "#059669", "shape": "stack", "parts": ["Chờ ", ("sec", "1"), " giây"], "defaults": {"sec": "1"}},
            {"key": "time_get", "cat": "time_os", "icon": "clock", "color": "#047857", "shape": "stack", "parts": ["Lấy ", ("fn", time_default), " lưu vào ", ("var", "t")], "defaults": {"var": "t", "fn": time_default}},
            {"key": "os_mkdir", "cat": "time_os", "icon": "folder", "color": "#047857", "shape": "stack", "parts": ["Tạo thư mục ", ("path", '"thu_muc_moi"')], "defaults": {"path": '"thu_muc_moi"'}},
            {"key": "os_get", "cat": "time_os", "icon": "folder", "color": "#065f46", "shape": "stack", "parts": ["Lấy ", ("fn", os_default), " đường dẫn ", ("args", '"."'), " lưu vào ", ("var", "kq")], "defaults": {"var": "kq", "fn": os_default, "args": '"."'}},
        ]

    # Ngôn ngữ tự nhiên cho tiếng Ả Rập (ar) và toàn bộ 38 ngôn ngữ còn lại
    p = PHRASE_PACKS.get(lang_code, PHRASE_PACKS["en"])
    # Với các ngôn ngữ không phải en/ar, tận dụng từ khóa bản địa trong lp kết hợp cấu trúc tự nhiên gọn gàng
    if lang_code not in ("en", "ar"):
        p = dict(PHRASE_PACKS["en"])
        p["show"] = lp["b_print"]
        p["ask"] = lp["b_input"]
        p["note"] = lp["b_comment"]
        p["set_var"] = lp["b_set"]
        p["create_fn"] = lp["b_fn"]
        p["run_fn"] = lp["b_call"]
        p["return_res"] = lp["b_return"]
        p["skip_err"] = lp["b_skip"]

    return [
        {"key": "when_start", "cat": "control", "icon": "flag", "color": "#f59e0b", "shape": "hat", "parts": [lp["b_start"]], "defaults": {}},
        {"key": "repeat", "cat": "control", "icon": "repeat", "color": "#d97706", "shape": "c_block", "parts": [lp["b_repeat"] + " ", ("count", "5"), " " + p["times_unit"]], "defaults": {"count": "5"}},
        {"key": "while", "cat": "control", "icon": "while", "color": "#d97706", "shape": "c_block", "parts": [lp["b_while"] + " ", ("cond", "x < 10")], "defaults": {"cond": "x < 10"}},
        {"key": "for_in", "cat": "control", "icon": "for", "color": "#d97706", "shape": "c_block", "parts": [lp["b_for"] + " ", ("var", "x"), " " + p["in_list"] + " ", ("iter", "range(5)")], "defaults": {"var": "x", "iter": "range(5)"}},
        {"key": "forever", "cat": "control", "icon": "forever", "color": "#b45309", "shape": "c_block", "parts": [lp["b_forever"]], "defaults": {}},
        {"key": "if", "cat": "control", "icon": "branch", "color": "#7c3aed", "shape": "c_block", "parts": [lp["b_if"] + " ", ("cond", "x > 5"), " " + p["then"]], "defaults": {"cond": "x > 5"}},
        {"key": "else_if", "cat": "control", "icon": "branch", "color": "#7c3aed", "shape": "c_block", "parts": [lp["b_elif"] + " ", ("cond", "x == 5"), " " + p["then"]], "defaults": {"cond": "x == 5"}},
        {"key": "else", "cat": "control", "icon": "branch", "color": "#7c3aed", "shape": "c_block", "parts": [lp["b_else"]], "defaults": {}},
        {"key": "break", "cat": "control", "icon": "stop", "color": "#b45309", "shape": "stack", "parts": [lp["b_break"]], "defaults": {}},

        {"key": "print", "cat": "display", "icon": "eye", "color": "#2563eb", "shape": "stack", "parts": [p["show"] + " ", ("val", '"Easco- 2.1"')], "defaults": {"val": '"Easco- 2.1"'}},
        {"key": "input_var", "cat": "display", "icon": "ask", "color": "#1d4ed8", "shape": "stack", "parts": [p["ask"] + " ", ("prompt", '"?"'), " " + p["save_to"] + " ", ("var", "x")], "defaults": {"var": "x", "prompt": '"?"'}},
        {"key": "comment", "cat": "display", "icon": "note", "color": "#475569", "shape": "stack", "parts": [p["note"] + " ", ("text", "...")], "defaults": {"text": "..."}},

        {"key": "set_var", "cat": "var_math", "icon": "var", "color": "#0891b2", "shape": "stack", "parts": [p["set_var"] + " ", ("var", "x"), " " + p["equals"] + " ", ("val", "10")], "defaults": {"var": "x", "val": "10"}},
        {"key": "var_op_calc", "cat": "var_math", "icon": "math", "color": "#0284c7", "shape": "stack", "parts": [p["calc"] + " ", ("var", "x"), " ", ("op", op_default), " ", ("val", "5")], "defaults": {"var": "x", "op": op_default, "val": "5"}},
        {"key": "round_step", "cat": "var_math", "icon": "round", "color": "#0e7490", "shape": "stack", "parts": [p["round"] + " ", ("val", "1000.4"), " " + p["step"] + " ", ("step", "5"), " " + p["mode"] + " ", ("mode", round_default), " " + p["save_to"] + " ", ("var", "kq")], "defaults": {"var": "kq", "step": "5", "val": "1000.4", "mode": round_default}},
        {"key": "cast_var", "cat": "var_math", "icon": "cast", "color": "#0284c7", "shape": "stack", "parts": [p["convert"] + " ", ("val", "x"), " " + p["to_type"] + " ", ("fn", cast_default), " " + p["save_to"] + " ", ("var", "y")], "defaults": {"var": "y", "fn": cast_default, "val": "x"}},
        {"key": "set_prec", "cat": "var_math", "icon": "prec", "color": "#0e7490", "shape": "stack", "parts": [p["prec"] + " ", ("prec", "28"), " " + p["digits"]], "defaults": {"prec": "28"}},

        {"key": "arr_create", "cat": "array_str", "icon": "list", "color": "#ea580c", "shape": "stack", "parts": [p["create_list"] + " ", ("var", "a"), " " + p["with_items"] + " ", ("items", "1, 2, 5, 3")], "defaults": {"var": "a", "items": "1, 2, 5, 3"}},
        {"key": "arr_add", "cat": "array_str", "icon": "list_add", "color": "#ea580c", "shape": "stack", "parts": [p["add_item"] + " ", ("item", "99"), " " + p["to_end_list"] + " ", ("var", "a")], "defaults": {"var": "a", "item": "99"}},
        {"key": "arr_del", "cat": "array_str", "icon": "list_del", "color": "#ea580c", "shape": "stack", "parts": [p["del_item"] + " ", ("target", "0"), " " + p["from_list"] + " ", ("var", "a")], "defaults": {"var": "a", "target": "0"}},
        {"key": "arr_set_idx", "cat": "array_str", "icon": "list_edit", "color": "#ea580c", "shape": "stack", "parts": [p["set_item"] + " ", ("idx", "0"), " " + p["of_list"] + " ", ("var", "a"), " " + p["with_val"] + " ", ("val", "99")], "defaults": {"var": "a", "idx": "0", "val": "99"}},
        {"key": "arr_stat", "cat": "array_str", "icon": "stat", "color": "#c2410c", "shape": "stack", "parts": [p["calc_stat"] + " ", ("fn", stat_default), " " + p["of_list_stat"] + " ", ("args", "a"), " " + p["save_to"] + " ", ("var", "kq")], "defaults": {"var": "kq", "fn": stat_default, "args": "a"}},
        {"key": "arr_arrange_set", "cat": "array_str", "icon": "sort", "color": "#c2410c", "shape": "stack", "parts": [p["sort_list"] + " ", ("arr", "a"), " " + p["save_to"] + " ", ("var", "b")], "defaults": {"var": "b", "arr": "a"}},

        {"key": "define_fn", "cat": "func_err", "icon": "func", "color": "#db2777", "shape": "c_block", "parts": [p["create_fn"] + " ", ("name", "f"), " " + p["with_params"] + " ", ("params", "x, y")], "defaults": {"name": "f", "params": "x, y"}},
        {"key": "call_fn", "cat": "func_err", "icon": "play", "color": "#db2777", "shape": "stack", "parts": [p["run_fn"] + " ", ("name", "f"), " " + p["with_args"] + " ", ("args", "3, 4")], "defaults": {"name": "f", "args": "3, 4"}},
        {"key": "set_call_fn", "cat": "func_err", "icon": "play", "color": "#be185d", "shape": "stack", "parts": [p["run_fn"] + " ", ("name", "f"), " " + p["with_args"] + " ", ("args", "3, 4"), " " + p["save_to"] + " ", ("var", "kq")], "defaults": {"var": "kq", "name": "f", "args": "3, 4"}},
        {"key": "return_val", "cat": "func_err", "icon": "ret", "color": "#be185d", "shape": "stack", "parts": [p["return_res"] + " ", ("val", "x + y")], "defaults": {"val": "x + y"}},
        {"key": "skip_err", "cat": "func_err", "icon": "shield", "color": "#dc2626", "shape": "stack", "parts": [p["skip_err"] + " ", ("err", "TLE")], "defaults": {"err": "TLE"}},

        {"key": "gui_window_var", "cat": "gui", "icon": "win", "color": "#7c3aed", "shape": "stack", "parts": [p["open_win"] + " ", ("var", "win"), " " + p["title"] + " ", ("title", '"App"'), " " + p["width"] + " ", ("w", "360"), " " + p["height"] + " ", ("h", "300")], "defaults": {"var": "win", "title": '"App"', "w": "360", "h": "300"}},
        {"key": "gui_win_text", "cat": "gui", "icon": "text", "color": "#6d28d9", "shape": "stack", "parts": [p["add_txt"] + " ", ("content", '"Hello"'), " " + p["size"] + " ", ("size", "12"), " " + p["on_win"] + " ", ("var", "win")], "defaults": {"var": "win", "content": '"Hello"', "size": "12"}},
        {"key": "gui_win_button", "cat": "gui", "icon": "btn", "color": "#6d28d9", "shape": "stack", "parts": [p["add_btn"] + " ", ("label", '"OK"'), " " + p["on_click"] + " ", ("fn", "act"), " " + p["on_win"] + " ", ("var", "win")], "defaults": {"var": "win", "label": '"OK"', "fn": "act"}},
        {"key": "gui_canvas", "cat": "gui", "icon": "canvas", "color": "#7c3aed", "shape": "stack", "parts": [p["create_cv"] + " ", ("var", "board"), " " + p["width"] + " ", ("w", "340"), " " + p["height"] + " ", ("h", "400"), " " + p["bg_col"] + " ", ("bg", '"#181b22"')], "defaults": {"var": "board", "w": "340", "h": "400", "bg": '"#181b22"'}},
        {"key": "gui_clear", "cat": "gui", "icon": "broom", "color": "#6d28d9", "shape": "stack", "parts": [p["clear_cv"] + " ", ("var", "board")], "defaults": {"var": "board"}},
        {"key": "gui_rect", "cat": "gui", "icon": "rect", "color": "#6d28d9", "shape": "stack", "parts": [p["draw_rect"] + " ", ("var", "board"), " " + p["from_pt"] + " (", ("x1", "40"), ",", ("y1", "40"), ") " + p["to_pt"] + " (", ("x2", "140"), ",", ("y2", "110"), ") " + p["color"] + " ", ("fill", '"#06b6d4"')], "defaults": {"var": "board", "x1": "40", "y1": "40", "x2": "140", "y2": "110", "fill": '"#06b6d4"', "outline": '""'}},
        {"key": "gui_oval", "cat": "gui", "icon": "oval", "color": "#6d28d9", "shape": "stack", "parts": [p["draw_oval"] + " ", ("var", "board"), " " + p["from_pt"] + " (", ("x1", "160"), ",", ("y1", "60"), ") " + p["to_pt"] + " (", ("x2", "230"), ",", ("y2", "130"), ") " + p["color"] + " ", ("fill", '"#facc15"')], "defaults": {"var": "board", "x1": "160", "y1": "60", "x2": "230", "y2": "130", "fill": '"#facc15"', "outline": '""'}},
        {"key": "gui_label", "cat": "gui", "icon": "text", "color": "#6d28d9", "shape": "stack", "parts": [p["draw_lbl"] + " ", ("text", '"Easco- 2.1"'), " " + p["at_pt"] + " (", ("x", "170"), ",", ("y", "25"), ") " + p["on_win"] + " ", ("var", "board"), " " + p["color"] + " ", ("fill", '"#ffffff"'), " " + p["size"] + " ", ("size", "13")], "defaults": {"var": "board", "x": "170", "y": "25", "text": '"Easco- 2.1"', "fill": '"#ffffff"', "size": "13"}},
        {"key": "gui_after", "cat": "gui", "icon": "timer", "color": "#5b21b6", "shape": "stack", "parts": [p["after_ms"] + " ", ("ms", "30"), " " + p["ms_run"] + " ", ("fn", "loop_fn"), " " + p["on_win"] + " ", ("var", "board")], "defaults": {"var": "board", "ms": "30", "fn": "loop_fn"}},
        {"key": "gui_dialog", "cat": "gui", "icon": "msg", "color": "#5b21b6", "shape": "stack", "parts": [p["show_dlg"] + " ", ("kind", dlg_default), " " + p["title"] + " ", ("title", '"Easco- 2.1"'), " " + p["msg"] + " ", ("msg", '"OK"')], "defaults": {"kind": dlg_default, "title": '"Easco- 2.1"', "msg": '"OK"'}},
        {"key": "gui_ask", "cat": "gui", "icon": "ask", "color": "#5b21b6", "shape": "stack", "parts": [p["ask_dlg"] + " ", ("kind", ask_default), " " + p["title"] + " ", ("title", '"?"'), " " + p["question"] + " ", ("msg", '"?"'), " " + p["save_to"] + " ", ("var", "ans")], "defaults": {"var": "ans", "kind": ask_default, "title": '"?"', "msg": '"?"'}},

        {"key": "ctrl_key", "cat": "sound_ctrl", "icon": "key", "color": "#0d9488", "shape": "stack", "parts": [p["on_key_p"] + " ", ("key", '"left"'), " " + p["then_run"] + " ", ("fn", "act")], "defaults": {"key": '"left"', "fn": "act"}},
        {"key": "ctrl_release", "cat": "sound_ctrl", "icon": "key", "color": "#0d9488", "shape": "stack", "parts": [p["on_key_r"] + " ", ("key", '"left"'), " " + p["then_run"] + " ", ("fn", "act")], "defaults": {"key": '"left"', "fn": "act"}},
        {"key": "sound_beep", "cat": "sound_ctrl", "icon": "sound", "color": "#0f766e", "shape": "stack", "parts": [p["beep"] + " ", ("freq", "800"), " " + p["hz_for"] + " ", ("ms", "200"), " " + p["ms_times"] + " ", ("times", "1")], "defaults": {"freq": "800", "ms": "200", "times": "1"}},
        {"key": "sound_note", "cat": "sound_ctrl", "icon": "note_mus", "color": "#0f766e", "shape": "stack", "parts": [p["play_note"] + " ", ("note", '"C5"'), " " + p["for_ms"] + " ", ("ms", "150"), " ms"], "defaults": {"note": '"C5"', "ms": "150"}},
        {"key": "sound_play", "cat": "sound_ctrl", "icon": "play", "color": "#115e59", "shape": "stack", "parts": [p["play_wav"] + " ", ("path", '"a.wav"')], "defaults": {"path": '"a.wav"'}},
        {"key": "sound_stop", "cat": "sound_ctrl", "icon": "stop", "color": "#115e59", "shape": "stack", "parts": [p["stop_snd"]], "defaults": {}},

        {"key": "time_start", "cat": "time_os", "icon": "clock", "color": "#059669", "shape": "stack", "parts": [p["tm_start"]], "defaults": {}},
        {"key": "time_sleep", "cat": "time_os", "icon": "hourglass", "color": "#059669", "shape": "stack", "parts": [p["tm_wait"] + " ", ("sec", "1"), " " + p["seconds"]], "defaults": {"sec": "1"}},
        {"key": "time_get", "cat": "time_os", "icon": "clock", "color": "#047857", "shape": "stack", "parts": [p["get_tm"] + " ", ("fn", time_default), " " + p["save_to"] + " ", ("var", "t")], "defaults": {"var": "t", "fn": time_default}},
        {"key": "os_mkdir", "cat": "time_os", "icon": "folder", "color": "#047857", "shape": "stack", "parts": [p["mk_dir"] + " ", ("path", '"dir"')], "defaults": {"path": '"dir"'}},
        {"key": "os_get", "cat": "time_os", "icon": "folder", "color": "#065f46", "shape": "stack", "parts": [p["get_os"] + " ", ("fn", os_default), " " + p["path"] + " ", ("args", '"."'), " " + p["save_to"] + " ", ("var", "kq")], "defaults": {"var": "kq", "fn": os_default, "args": '"."'}},
    ]


class VisualBlock:
    def __init__(self, uid, key, values=None, x=40, y=40):
        self.uid = uid
        self.key = key
        self._spec_map = {it["key"]: it for it in build_block_catalog("vi")}
        if key not in self._spec_map:
            self.key = "comment"
        spec = self._spec_map[self.key]
        self.values = dict(spec["defaults"])
        if values:
            self.values.update(values)
        self.x = x
        self.y = y
        self.parent_uid = None
        self.next_uid = None
        self.first_child_uid = None
        self.collapsed = False
        self._order = uid
        self.width = 250
        self.height = 40
        self.inner_height = 32

    @property
    def spec(self):
        return self._spec_map[self.key]

    @property
    def shape(self):
        return self.spec["shape"]

    @property
    def icon_kind(self):
        return self.spec.get("icon", "math")

    @property
    def color(self):
        return self.spec["color"]

    def parts(self, lang="vi"):
        cur_map = {it["key"]: it for it in build_block_catalog(lang)}
        return cur_map[self.key]["parts"]


def _shade_hex(hex_color, factor):
    h = hex_color.lstrip("#")
    r = max(0, min(255, int(int(h[0:2], 16) * factor)))
    g = max(0, min(255, int(int(h[2:4], 16) * factor)))
    b = max(0, min(255, int(int(h[4:6], 16) * factor)))
    return "#" + f"{r:02x}{g:02x}{b:02x}"


def _build_rounded_block_poly(x, y, w, h, shape, z=1.0, collapsed=False, inner_h=32):
    r = max(5.0, 12.0 * z)
    r = min(r, w * 0.22, h * 0.34)
    notch_x = x + 24 * z
    nw1, nw2, nw3, nh = 4 * z, 18 * z, 22 * z, 6 * z

    def arc_pts(cx, cy, rad, a1, a2, steps=5):
        pts = []
        for s in range(steps + 1):
            ang = _pymath.radians(a1 + (a2 - a1) * (s / steps))
            pts.extend([cx + rad * _pymath.cos(ang), cy + rad * _pymath.sin(ang)])
        return pts

    if shape == "hat":
        pts = []
        pts.extend([x, y + 16 * z, x + 16 * z, y + 4 * z, x + 32 * z, y, x + 102 * z, y, x + 118 * z, y + 5 * z, x + 132 * z, y + 13 * z])
        pts.extend(arc_pts(x + w - r, y + 13 * z + r, r, -90, 0))
        pts.extend(arc_pts(x + w - r, y + h - r, r, 0, 90))
        pts.extend([notch_x + nw3, y + h, notch_x + nw2, y + h + nh, notch_x + nw1, y + h + nh, notch_x, y + h])
        pts.extend(arc_pts(x + r, y + h - r, r, 90, 180))
        return pts

    if shape == "c_block" and not collapsed:
        hh = 38 * z
        ih = inner_h * z
        fh = 22 * z
        arm = 24 * z
        r_in = max(4.0, 8.0 * z)
        in_notch = x + arm + 18 * z
        pts = []
        pts.extend(arc_pts(x + r, y + r, r, 180, 270))
        pts.extend([notch_x, y, notch_x + nw1, y + nh, notch_x + nw2, y + nh, notch_x + nw3, y])
        pts.extend(arc_pts(x + w - r, y + r, r, 270, 360))
        pts.extend(arc_pts(x + w - r, y + hh - r, r, 0, 90))
        pts.extend([in_notch + nw3, y + hh, in_notch + nw2, y + hh + nh, in_notch + nw1, y + hh + nh, in_notch, y + hh])
        pts.extend(arc_pts(x + arm + r_in, y + hh + r_in, r_in, 270, 180))
        pts.extend(arc_pts(x + arm + r_in, y + hh + ih - r_in, r_in, 180, 90))
        pts.extend(arc_pts(x + w - r, y + hh + ih + r, r, 270, 360))
        pts.extend(arc_pts(x + w - r, y + hh + ih + fh - r, r, 0, 90))
        pts.extend([notch_x + nw3, y + hh + ih + fh, notch_x + nw2, y + hh + ih + fh + nh, notch_x + nw1, y + hh + ih + fh + nh, notch_x, y + hh + ih + fh])
        pts.extend(arc_pts(x + r, y + hh + ih + fh - r, r, 90, 180))
        return pts

    pts = []
    pts.extend(arc_pts(x + r, y + r, r, 180, 270))
    pts.extend([notch_x, y, notch_x + nw1, y + nh, notch_x + nw2, y + nh, notch_x + nw3, y])
    pts.extend(arc_pts(x + w - r, y + r, r, 270, 360))
    pts.extend(arc_pts(x + w - r, y + h - r, r, 0, 90))
    pts.extend([notch_x + nw3, y + h, notch_x + nw2, y + h + nh, notch_x + nw1, y + h + nh, notch_x, y + h])
    pts.extend(arc_pts(x + r, y + h - r, r, 90, 180))
    return pts


def _draw_pill_box(canvas, x1, y1, x2, y2, fill, outline, width=1.1, tags=()):
    h = max(4.0, y2 - y1)
    r = min(h * 0.48, (x2 - x1) * 0.35)
    pts = []
    for cx, cy, a1, a2 in [
        (x1 + r, y1 + r, 180, 270),
        (x2 - r, y1 + r, 270, 360),
        (x2 - r, y2 - r, 0, 90),
        (x1 + r, y2 - r, 90, 180),
    ]:
        for s in range(5):
            ang = _pymath.radians(a1 + (a2 - a1) * (s / 4.0))
            pts.extend([cx + r * _pymath.cos(ang), cy + r * _pymath.sin(ang)])
    return canvas.create_polygon(pts, fill=fill, outline=outline, width=width, smooth=False, tags=tags)


def _draw_inline_block_icon(canvas, cx, cy, kind, z=1.0, tags=()):
    """Vẽ biểu tượng vector nhỏ sắc nét trực tiếp bên trong từng khối (dạng huy hiệu tròn nhẹ)."""
    r = 8.2 * z
    canvas.create_oval(cx - r, cy - r, cx + r, cy + r, fill="#ffffff", outline="", stipple="", tags=tags)
    # Lớp phủ mờ kiểu huy hiệu bán trong suốt (dùng tông sáng nhẹ)
    canvas.itemconfigure(canvas.find_all()[-1], fill="#f8fafc")

    if kind == "flag":
        canvas.create_line(cx - 3.2 * z, cy - 4.5 * z, cx - 3.2 * z, cy + 4.8 * z, fill="#0f172a", width=max(1.2, 1.5 * z), tags=tags)
        canvas.create_polygon(cx - 2.6 * z, cy - 4.2 * z, cx + 4.8 * z, cy - 2.0 * z, cx + 2.6 * z, cy + 0.2 * z, cx + 4.8 * z, cy + 2.2 * z, cx - 2.6 * z, cy + 2.2 * z, fill="#16a34a", outline="", tags=tags)
    elif kind in ("forever", "repeat", "while", "for"):
        canvas.create_arc(cx - 4.5 * z, cy - 4.5 * z, cx + 4.5 * z, cy + 4.5 * z, start=35, extent=275, style=tk.ARC, outline="#b45309", width=max(1.3, 1.7 * z), tags=tags)
        canvas.create_polygon(cx + 2.2 * z, cy - 5.2 * z, cx + 5.5 * z, cy - 2.2 * z, cx + 1.5 * z, cy - 1.5 * z, fill="#b45309", outline="", tags=tags)
        if kind == "forever":
            canvas.create_text(cx, cy + 0.3 * z, text="∞", fill="#92400e", font=("Segoe UI", max(6, int(round(7.5 * z))), "bold"), tags=tags)
    elif kind == "branch":
        canvas.create_line(cx - 4 * z, cy, cx, cy, fill="#6d28d9", width=max(1.2, 1.5 * z), tags=tags)
        canvas.create_line(cx, cy, cx + 3.8 * z, cy - 3.2 * z, fill="#6d28d9", width=max(1.2, 1.5 * z), tags=tags)
        canvas.create_line(cx, cy, cx + 3.8 * z, cy + 3.2 * z, fill="#6d28d9", width=max(1.2, 1.5 * z), tags=tags)
    elif kind == "stop":
        canvas.create_rectangle(cx - 3.2 * z, cy - 3.2 * z, cx + 3.2 * z, cy + 3.2 * z, fill="#dc2626", outline="", tags=tags)
    elif kind == "eye":
        canvas.create_oval(cx - 5 * z, cy - 3 * z, cx + 5 * z, cy + 3 * z, outline="#1d4ed8", width=max(1.2, 1.4 * z), tags=tags)
        canvas.create_oval(cx - 1.8 * z, cy - 1.8 * z, cx + 1.8 * z, cy + 1.8 * z, fill="#2563eb", outline="", tags=tags)
    elif kind in ("ask", "msg"):
        canvas.create_text(cx, cy, text="?" if kind == "ask" else "!", fill="#1d4ed8", font=("Segoe UI", max(6, int(round(8.5 * z))), "bold"), tags=tags)
    elif kind == "note":
        canvas.create_line(cx - 3.5 * z, cy - 2 * z, cx + 3.5 * z, cy - 2 * z, fill="#475569", width=max(1.1, 1.3 * z), tags=tags)
        canvas.create_line(cx - 3.5 * z, cy + 1.8 * z, cx + 2 * z, cy + 1.8 * z, fill="#475569", width=max(1.1, 1.3 * z), tags=tags)
    elif kind in ("var", "math", "round", "cast", "prec"):
        sym = {"var": "x", "math": "±", "round": "≈", "cast": "⇄", "prec": "."}.get(kind, "±")
        canvas.create_text(cx, cy - 0.3 * z, text=sym, fill="#0369a1", font=("Segoe UI", max(6, int(round(8.5 * z))), "bold"), tags=tags)
    elif kind in ("list", "list_add", "list_del", "list_edit", "stat", "sort"):
        sym = {"list": "≡", "list_add": "+", "list_del": "−", "list_edit": "✎", "stat": "Σ", "sort": "⇅"}.get(kind, "≡")
        canvas.create_text(cx, cy - 0.3 * z, text=sym, fill="#c2410c", font=("Segoe UI", max(6, int(round(8.5 * z))), "bold"), tags=tags)
    elif kind in ("func", "play", "ret", "shield"):
        if kind == "play":
            canvas.create_polygon(cx - 2.4 * z, cy - 3.5 * z, cx + 4.0 * z, cy, cx - 2.4 * z, cy + 3.5 * z, fill="#be185d", outline="", tags=tags)
        else:
            sym = {"func": "ƒ", "ret": "↩", "shield": "✓"}.get(kind, "ƒ")
            canvas.create_text(cx, cy - 0.3 * z, text=sym, fill="#be185d", font=("Georgia", max(6, int(round(8.5 * z))), "bold italic"), tags=tags)
    elif kind in ("win", "canvas", "rect", "oval", "text", "btn", "broom", "timer"):
        if kind == "rect":
            canvas.create_rectangle(cx - 3.5 * z, cy - 2.6 * z, cx + 3.5 * z, cy + 2.6 * z, fill="#7c3aed", outline="", tags=tags)
        elif kind == "oval":
            canvas.create_oval(cx - 3.5 * z, cy - 3.5 * z, cx + 3.5 * z, cy + 3.5 * z, fill="#eab308", outline="#7c3aed", width=1, tags=tags)
        else:
            sym = {"win": "❐", "canvas": "▤", "text": "T", "btn": "◉", "broom": "⌫", "timer": "↻"}.get(kind, "❐")
            canvas.create_text(cx, cy - 0.2 * z, text=sym, fill="#6d28d9", font=("Segoe UI", max(6, int(round(8 * z))), "bold"), tags=tags)
    elif kind in ("key", "sound", "note_mus"):
        sym = {"key": "⌨", "sound": "♪", "note_mus": "♫"}.get(kind, "♪")
        canvas.create_text(cx, cy - 0.2 * z, text=sym, fill="#0f766e", font=("Segoe UI", max(6, int(round(8.5 * z))), "bold"), tags=tags)
    elif kind in ("clock", "hourglass", "folder"):
        sym = {"clock": "◷", "hourglass": "⏳", "folder": "📁"}.get(kind, "◷")
        canvas.create_text(cx, cy - 0.2 * z, text=sym, fill="#047857", font=("Segoe UI", max(6, int(round(8 * z))), "bold"), tags=tags)


def create_vector_icon(parent, kind, bg_color, size=18):
    c = tk.Canvas(parent, width=size, height=size, bg=bg_color, highlightthickness=0, bd=0)
    if kind == "flag":
        c.create_rectangle(3, 2, 5, 16, fill="#f8fafc", outline="#1e293b", width=0.6)
        c.create_polygon(5, 3, 16, 6, 13, 9, 16, 12, 5, 12, fill="#22c55e", outline="#15803d", width=1)
    elif kind == "open":
        c.create_polygon(2, 5, 7, 5, 9, 7, 16, 7, 16, 15, 2, 15, fill="#fbbf24", outline="#b45309", width=1)
    elif kind == "save":
        c.create_rectangle(3, 3, 15, 15, fill="#38bdf8", outline="#0369a1", width=1)
        c.create_rectangle(5, 3, 12, 7, fill="#0f172a", outline="")
        c.create_rectangle(5, 10, 13, 15, fill="#e0f2fe", outline="")
    elif kind == "clear":
        c.create_line(4, 5, 14, 5, fill="#ef4444", width=1.6)
        c.create_rectangle(7, 3, 11, 5, outline="#ef4444", width=1.2)
        c.create_polygon(5, 6, 13, 6, 12, 15, 6, 15, fill="#fee2e2", outline="#dc2626", width=1.3)
    elif kind == "func":
        c.create_text(9, 9, text="ƒ", fill="#ec4899", font=("Georgia", 12, "bold italic"))
    elif kind == "search":
        c.create_oval(3, 3, 12, 12, outline="#eab308", width=1.7)
        c.create_line(11, 11, 16, 16, fill="#eab308", width=1.8)
    elif kind == "tidy":
        c.create_rectangle(3, 3, 8, 7, fill="#10b981", outline="")
        c.create_rectangle(3, 10, 8, 14, fill="#10b981", outline="")
        c.create_rectangle(10, 3, 15, 7, fill="#3b82f6", outline="")
        c.create_rectangle(10, 10, 15, 14, fill="#3b82f6", outline="")
    elif kind == "fit":
        c.create_line(3, 6, 3, 3, 6, 3, fill="#8b5cf6", width=1.6)
        c.create_line(12, 3, 15, 3, 15, 6, fill="#8b5cf6", width=1.6)
        c.create_line(3, 12, 3, 15, 6, 15, fill="#8b5cf6", width=1.6)
        c.create_line(12, 15, 15, 15, 15, 12, fill="#8b5cf6", width=1.6)
    elif kind == "setting":
        c.create_oval(4, 4, 14, 14, outline="#64748b", width=2)
        c.create_oval(7, 7, 11, 11, fill=bg_color, outline="#64748b", width=1.4)
        for x1, y1, x2, y2 in [(8, 1, 10, 4), (8, 14, 10, 17), (1, 8, 4, 10), (14, 8, 17, 10)]:
            c.create_rectangle(x1, y1, x2, y2, fill="#64748b", outline="")
    elif kind == "guide":
        c.create_rectangle(3, 3, 9, 15, fill="#38bdf8", outline="#0284c7", width=1)
        c.create_rectangle(9, 3, 15, 15, fill="#0ea5e9", outline="#0284c7", width=1)
    elif kind == "out":
        c.create_rectangle(2, 3, 16, 15, fill="#0f172a", outline="#22c55e", width=1.4)
        c.create_line(5, 7, 8, 9, 5, 11, fill="#4ade80", width=1.5)
        c.create_line(9, 11, 13, 11, fill="#4ade80", width=1.5)
    elif kind == "gui":
        c.create_rectangle(2, 3, 16, 15, fill="#1e1b4b", outline="#a855f7", width=1.4)
        c.create_line(2, 6, 16, 6, fill="#a855f7", width=1.2)
        c.create_oval(4, 4, 5.5, 5.5, fill="#f87171", outline="")
        c.create_oval(7, 4, 8.5, 5.5, fill="#facc15", outline="")
    elif kind == "control":
        c.create_arc(3, 3, 15, 15, start=40, extent=280, style=tk.ARC, outline="#f59e0b", width=1.8)
        c.create_polygon(13, 3, 16, 7, 11, 7, fill="#f59e0b", outline="")
    elif kind == "display":
        c.create_oval(2, 5, 16, 13, outline="#3b82f6", width=1.6)
        c.create_oval(7, 7, 11, 11, fill="#60a5fa", outline="")
    elif kind == "var_math":
        c.create_line(4, 6, 14, 6, fill="#06b6d4", width=1.7)
        c.create_line(4, 12, 14, 12, fill="#06b6d4", width=1.7)
        c.create_line(9, 3, 9, 9, fill="#06b6d4", width=1.7)
    elif kind == "array_str":
        c.create_line(5, 3, 3, 3, 3, 15, 5, 15, fill="#f97316", width=1.7)
        c.create_line(13, 3, 15, 3, 15, 15, 13, 15, fill="#f97316", width=1.7)
        c.create_oval(6, 8, 8, 10, fill="#fb923c", outline="")
        c.create_oval(10, 8, 12, 10, fill="#fb923c", outline="")
    elif kind == "func_err":
        c.create_text(9, 9, text="ƒ", fill="#ec4899", font=("Georgia", 11, "bold italic"))
    elif kind == "sound_ctrl":
        c.create_polygon(3, 7, 7, 7, 11, 3, 11, 15, 7, 11, 3, 11, fill="#14b8a6", outline="")
        c.create_arc(11, 5, 16, 13, start=-60, extent=120, style=tk.ARC, outline="#2dd4bf", width=1.6)
    elif kind == "time_os":
        c.create_oval(3, 3, 15, 15, outline="#10b981", width=1.6)
        c.create_line(9, 9, 9, 5, fill="#34d399", width=1.6)
        c.create_line(9, 9, 13, 9, fill="#34d399", width=1.6)
    else:
        c.create_oval(3, 3, 15, 15, outline="#64748b", width=1.5)
        c.create_oval(7, 7, 11, 11, fill="#3b82f6", outline="")
    return c


def _split_top_level_args(arg_str):
    args, cur, depth, in_q, esc = [], [], 0, None, False
    for ch in arg_str:
        if in_q:
            cur.append(ch)
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == in_q:
                in_q = None
            continue
        if ch in ('"', "'"):
            in_q = ch
            cur.append(ch)
        elif ch in ("(", "["):
            depth += 1
            cur.append(ch)
        elif ch in (")", "]"):
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            args.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur or arg_str.strip():
        args.append("".join(cur).strip())
    return [a for a in args if a != ""]


def block_to_easco_line(block, indent_level=0):
    pad = "    " * indent_level
    k = block.key
    v = block.values

    def g(key, default=""):
        val = v.get(key, default)
        return default if val is None else val

    if k == "when_start":
        return pad + "// start"
    if k == "comment":
        return (pad + "// " + str(g("text", ""))).rstrip()
    if k == "repeat":
        return pad + "repeat " + str(g("count", "5")) + ":"
    if k == "while":
        return pad + "while " + str(g("cond", "x < 10")) + ":"
    if k == "for_in":
        return pad + "for " + str(g("var", "x")) + " in " + str(g("iter", "a")) + ":"
    if k == "forever":
        return pad + "forever:"
    if k == "if":
        return pad + "if " + str(g("cond", "x > 5")) + ":"
    if k == "else_if":
        return pad + "else if " + str(g("cond", "x == 5")) + ":"
    if k == "else":
        return pad + "else:"
    if k == "break":
        return pad + "break"
    if k == "print":
        return pad + "print " + str(g("val", '""'))
    if k == "input_var":
        return pad + str(g("var", "x")) + " = input(" + str(g("prompt", '""')) + ")"
    if k == "set_var":
        return pad + str(g("var", "x")) + " = " + str(g("val", "0"))
    if k == "var_op_calc":
        vn = str(g("var", "x"))
        op_code = _op_code_from_label(g("op", "cộng"), MATH_OPS_SPEC, "+")
        val = str(g("val", "1"))
        if op_code == "root":
            return pad + vn + " = math.root[" + val + "](" + vn + ")"
        if op_code == "^":
            return pad + vn + " = math.power(" + vn + ", " + val + ")"
        return pad + vn + " = " + vn + " " + op_code + " " + val
    if k == "round_step":
        m_code = _op_code_from_label(g("mode", "lên"), ROUND_MODES_SPEC, "nearest")
        if m_code == "nearest":
            return pad + str(g("var", "kq")) + " = round:" + str(g("step", "5")) + "(" + str(g("val", "0")) + ")"
        return pad + str(g("var", "kq")) + " = round:" + str(g("step", "5")) + "(" + str(g("val", "0")) + ", '" + m_code + "')"
    if k == "set_prec":
        return pad + "prec = " + str(g("prec", "28"))
    if k == "cast_var":
        fn_code = _op_code_from_label(g("fn", "số nguyên"), CAST_OPS_SPEC, "int")
        return pad + str(g("var", "y")) + " = " + fn_code + "(" + str(g("val", "x")) + ")"
    if k == "arr_create":
        return pad + str(g("var", "a")) + " = [" + str(g("items", "")) + "]"
    if k == "arr_set_idx":
        return pad + str(g("var", "a")) + "[" + str(g("idx", "0")) + "] = " + str(g("val", "0"))
    if k == "arr_add":
        return pad + str(g("var", "a")) + ".add(" + str(g("item", "0")) + ")"
    if k == "arr_del":
        return pad + str(g("var", "a")) + ".del(" + str(g("target", "0")) + ")"
    if k == "arr_stat":
        fn_code = _op_code_from_label(g("fn", "trung bình cộng"), STAT_OPS_SPEC, "avg")
        return pad + str(g("var", "kq")) + " = " + fn_code + "(" + str(g("args", "a")) + ")"
    if k == "arr_arrange_set":
        return pad + str(g("var", "b")) + " = arrange(" + str(g("arr", "a")) + ")"
    if k == "define_fn":
        return pad + "define " + str(g("name", "f")) + "(" + str(g("params", "")) + "):"
    if k == "call_fn":
        return pad + str(g("name", "f")) + "(" + str(g("args", "")) + ")"
    if k == "set_call_fn":
        return pad + str(g("var", "kq")) + " = " + str(g("name", "f")) + "(" + str(g("args", "")) + ")"
    if k == "return_val":
        rv = str(g("val", "")).strip()
        return (pad + "return " + rv) if rv else (pad + "return")
    if k == "skip_err":
        return pad + "skip(" + str(g("err", "TLE")) + ")"
    if k == "gui_window_var":
        return pad + str(g("var", "win")) + " = GUI.window(" + str(g("title", '"App"')) + ", " + str(g("w", "360")) + ", " + str(g("h", "300")) + ")"
    if k == "gui_win_text":
        return pad + str(g("var", "win")) + ".text(" + str(g("content", '"Hello"')) + ", " + str(g("size", "12")) + ")"
    if k == "gui_win_button":
        return pad + str(g("var", "win")) + ".button(" + str(g("label", '"OK"')) + ", " + str(g("fn", "act")) + ")"
    if k == "gui_canvas":
        return pad + str(g("var", "board")) + " = GUI.canvas(" + str(g("w", "340")) + ", " + str(g("h", "400")) + ", " + str(g("bg", '"#181b22"')) + ")"
    if k == "gui_clear":
        return pad + str(g("var", "board")) + ".clear()"
    if k == "gui_rect":
        fill = str(g("fill", '"#06b6d4"'))
        outl = str(g("outline", '""')).strip()
        base = pad + str(g("var", "board")) + ".rect(" + str(g("x1", "40")) + ", " + str(g("y1", "40")) + ", " + str(g("x2", "140")) + ", " + str(g("y2", "110")) + ", " + fill
        return (base + ", " + outl + ")") if (outl and outl not in ('""', "''")) else (base + ")")
    if k == "gui_oval":
        fill = str(g("fill", '"#facc15"'))
        outl = str(g("outline", '""')).strip()
        base = pad + str(g("var", "board")) + ".oval(" + str(g("x1", "160")) + ", " + str(g("y1", "60")) + ", " + str(g("x2", "230")) + ", " + str(g("y2", "130")) + ", " + fill
        return (base + ", " + outl + ")") if (outl and outl not in ('""', "''")) else (base + ")")
    if k == "gui_label":
        return pad + str(g("var", "board")) + ".label(" + str(g("x", "170")) + ", " + str(g("y", "25")) + ", " + str(g("text", '"Easco- 2.1"')) + ", " + str(g("fill", '"#ffffff"')) + ", " + str(g("size", "13")) + ")"
    if k == "gui_after":
        return pad + str(g("var", "board")) + ".after(" + str(g("ms", "30")) + ", " + str(g("fn", "loop_fn")) + ")"
    if k == "gui_dialog":
        k_code = _op_code_from_label(g("kind", "thông báo"), DIALOG_OPS_SPEC, "alert")
        return pad + "GUI." + k_code + "(" + str(g("title", '"Easco- 2.1"')) + ", " + str(g("msg", '"OK"')) + ")"
    if k == "gui_ask":
        k_code = _op_code_from_label(g("kind", "nhập chữ"), ASK_OPS_SPEC, "prompt")
        return pad + str(g("var", "ans")) + " = GUI." + k_code + "(" + str(g("title", '"Ask"')) + ", " + str(g("msg", '"?"')) + ")"
    if k == "ctrl_key":
        return pad + "control.ifpresskey(" + str(g("key", '"left"')) + ", " + str(g("fn", "act")) + ")"
    if k == "ctrl_release":
        return pad + "control.on_release(" + str(g("key", '"left"')) + ", " + str(g("fn", "act")) + ")"
    if k == "sound_beep":
        return pad + "sound.beep(" + str(g("freq", "800")) + ", " + str(g("ms", "200")) + ", " + str(g("times", "1")) + ")"
    if k == "sound_note":
        return pad + "sound.note(" + str(g("note", '"C5"')) + ", " + str(g("ms", "150")) + ")"
    if k == "sound_play":
        return pad + "sound.play(" + str(g("path", '"a.wav"')) + ")"
    if k == "sound_stop":
        return pad + "sound.stop()"
    if k == "time_start":
        return pad + "time.start()"
    if k == "time_sleep":
        return pad + "time.sleep(" + str(g("sec", "1")) + ")"
    if k == "time_get":
        fn_code = _op_code_from_label(g("fn", "thời gian đã trôi qua"), TIME_OPS_SPEC, "elapsed")
        return pad + str(g("var", "t")) + " = time." + fn_code + "()"
    if k == "os_mkdir":
        return pad + "os.mkdir(" + str(g("path", '"dir"')) + ")"
    if k == "os_get":
        fn_code = _op_code_from_label(g("fn", "danh sách tệp trong"), OS_OPS_SPEC, "list")
        return pad + str(g("var", "kq")) + " = os." + fn_code + "(" + str(g("args", '"."')) + ")"
    return pad + "// " + str(k)


def parse_easco_line_to_block(stmt, lang="vi"):
    s = stmt.strip()
    if s in ("// start", "// Bắt đầu chương trình E-"):
        return ("when_start", {})
    if s.startswith("//"):
        return ("comment", {"text": s[2:].strip()})
    if s == "forever:":
        return ("forever", {})
    if s == "else:":
        return ("else", {})
    if s == "break":
        return ("break", {})
    m = _re.fullmatch(r"repeat\s+(.+):", s)
    if m:
        return ("repeat", {"count": m.group(1).strip()})
    m = _re.fullmatch(r"while\s+(.+):", s)
    if m:
        return ("while", {"cond": m.group(1).strip()})
    m = _re.fullmatch(r"for\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+(.+):", s)
    if m:
        return ("for_in", {"var": m.group(1), "iter": m.group(2).strip()})
    m = _re.fullmatch(r"else\s+if\s+(.+):", s)
    if m:
        return ("else_if", {"cond": m.group(1).strip()})
    m = _re.fullmatch(r"if\s+(.+):", s)
    if m:
        return ("if", {"cond": m.group(1).strip()})
    m = _re.fullmatch(r"define\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*:", s)
    if m:
        return ("define_fn", {"name": m.group(1), "params": m.group(2).strip()})
    if s == "return" or s.startswith("return "):
        return ("return_val", {"val": s[7:].strip() if len(s) > 6 else ""})
    m = _re.fullmatch(r"skip\s*\((.+)\)", s)
    if m:
        return ("skip_err", {"err": m.group(1).strip()})
    if s.startswith("print "):
        return ("print", {"val": s[6:].strip()})
    if s == "time.start()":
        return ("time_start", {})
    m = _re.fullmatch(r"time\.(?:sleep|wait)\((.+)\)", s)
    if m:
        return ("time_sleep", {"sec": m.group(1).strip()})
    m = _re.fullmatch(r"sound\.beep\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(1))
        return ("sound_beep", {"freq": parts[0] if len(parts) > 0 else "800", "ms": parts[1] if len(parts) > 1 else "200", "times": parts[2] if len(parts) > 2 else "1"})
    m = _re.fullmatch(r"sound\.note\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(1))
        return ("sound_note", {"note": parts[0] if len(parts) > 0 else '"C5"', "ms": parts[1] if len(parts) > 1 else "150"})
    m = _re.fullmatch(r"sound\.play\((.+)\)", s)
    if m:
        return ("sound_play", {"path": m.group(1).strip()})
    if s == "sound.stop()":
        return ("sound_stop", {})
    m = _re.fullmatch(r"os\.mkdir\((.+)\)", s)
    if m:
        return ("os_mkdir", {"path": m.group(1).strip()})
    m = _re.fullmatch(r"GUI\.(alert|warning|error)\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_dialog", {"kind": _op_label_from_code(m.group(1), DIALOG_OPS_SPEC, lang), "title": parts[0] if len(parts) > 0 else '"Easco- 2.1"', "msg": parts[1] if len(parts) > 1 else '"OK"'})
    m = _re.fullmatch(r"control\.ifpresskey\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(1))
        return ("ctrl_key", {"key": parts[0] if len(parts) > 0 else '"left"', "fn": parts[1] if len(parts) > 1 else "act"})
    m = _re.fullmatch(r"control\.on_release\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(1))
        return ("ctrl_release", {"key": parts[0] if len(parts) > 0 else '"left"', "fn": parts[1] if len(parts) > 1 else "act"})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.text\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_win_text", {"var": m.group(1), "content": parts[0] if len(parts) > 0 else '"Hello"', "size": parts[1] if len(parts) > 1 else "12"})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.button\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_win_button", {"var": m.group(1), "label": parts[0] if len(parts) > 0 else '"OK"', "fn": parts[1] if len(parts) > 1 else "act"})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.clear\(\s*\)", s)
    if m:
        return ("gui_clear", {"var": m.group(1)})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.rect\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_rect", {"var": m.group(1), "x1": parts[0] if len(parts) > 0 else "40", "y1": parts[1] if len(parts) > 1 else "40", "x2": parts[2] if len(parts) > 2 else "140", "y2": parts[3] if len(parts) > 3 else "110", "fill": parts[4] if len(parts) > 4 else '"#06b6d4"', "outline": parts[5] if len(parts) > 5 else '""'})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.oval\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_oval", {"var": m.group(1), "x1": parts[0] if len(parts) > 0 else "160", "y1": parts[1] if len(parts) > 1 else "60", "x2": parts[2] if len(parts) > 2 else "230", "y2": parts[3] if len(parts) > 3 else "130", "fill": parts[4] if len(parts) > 4 else '"#facc15"', "outline": parts[5] if len(parts) > 5 else '""'})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.label\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_label", {"var": m.group(1), "x": parts[0] if len(parts) > 0 else "170", "y": parts[1] if len(parts) > 1 else "25", "text": parts[2] if len(parts) > 2 else '"Easco- 2.1"', "fill": parts[3] if len(parts) > 3 else '"#ffffff"', "size": parts[4] if len(parts) > 4 else "13"})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.after\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_after", {"var": m.group(1), "ms": parts[0] if len(parts) > 0 else "30", "fn": parts[1] if len(parts) > 1 else "loop_fn"})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.add\((.+)\)", s)
    if m:
        return ("arr_add", {"var": m.group(1), "item": m.group(2).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.del\((.+)\)", s)
    if m:
        return ("arr_del", {"var": m.group(1), "target": m.group(2).strip()})
    m = _re.fullmatch(r"prec\s*=\s*(.+)", s)
    if m:
        return ("set_prec", {"prec": m.group(1).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*GUI\.window\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_window_var", {"var": m.group(1), "title": parts[0] if len(parts) > 0 else '"App"', "w": parts[1] if len(parts) > 1 else "360", "h": parts[2] if len(parts) > 2 else "300"})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*GUI\.canvas\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(2))
        return ("gui_canvas", {"var": m.group(1), "w": parts[0] if len(parts) > 0 else "340", "h": parts[1] if len(parts) > 1 else "400", "bg": parts[2] if len(parts) > 2 else '"#181b22"'})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*GUI\.(confirm|prompt)\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(3))
        return ("gui_ask", {"var": m.group(1), "kind": _op_label_from_code(m.group(2), ASK_OPS_SPEC, lang), "title": parts[0] if len(parts) > 0 else '"Ask"', "msg": parts[1] if len(parts) > 1 else '"?"'})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*input\((.*)\)", s)
    if m:
        return ("input_var", {"var": m.group(1), "prompt": m.group(2).strip() or '""'})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*round\s*:\s*([^(\s]+)\s*\((.+)\)", s)
    if m:
        parts = _split_top_level_args(m.group(3))
        raw_m = parts[1].strip("'\"") if len(parts) > 1 else "nearest"
        return ("round_step", {"var": m.group(1), "step": m.group(2).strip(), "val": parts[0] if len(parts) > 0 else "0", "mode": _op_label_from_code(raw_m, ROUND_MODES_SPEC, lang)})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*arrange\((.+)\)", s)
    if m:
        return ("arr_arrange_set", {"var": m.group(1), "arr": m.group(2).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(min|max|avg|len)\((.+)\)", s)
    if m:
        return ("arr_stat", {"var": m.group(1), "fn": _op_label_from_code(m.group(2), STAT_OPS_SPEC, lang), "args": m.group(3).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(int|float|decimal|str)\((.+)\)", s)
    if m:
        return ("cast_var", {"var": m.group(1), "fn": _op_label_from_code(m.group(2), CAST_OPS_SPEC, lang), "val": m.group(3).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*math\.root\[(.+?)\]\(\s*\1\s*\)", s)
    if m:
        return ("var_op_calc", {"var": m.group(1), "op": _op_label_from_code("root", MATH_OPS_SPEC, lang), "val": m.group(2).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*math\.power\(\s*\1\s*,\s*(.+)\)", s)
    if m:
        return ("var_op_calc", {"var": m.group(1), "op": _op_label_from_code("^", MATH_OPS_SPEC, lang), "val": m.group(2).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*\1\s*([+\-*/%])\s*(.+)", s)
    if m:
        return ("var_op_calc", {"var": m.group(1), "op": _op_label_from_code(m.group(2), MATH_OPS_SPEC, lang), "val": m.group(3).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*time\.(now|elapsed)\(\s*\)", s)
    if m:
        return ("time_get", {"var": m.group(1), "fn": _op_label_from_code(m.group(2), TIME_OPS_SPEC, lang)})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*os\.(cwd|list|exists|name)\((.*)\)", s)
    if m:
        return ("os_get", {"var": m.group(1), "fn": _op_label_from_code(m.group(2), OS_OPS_SPEC, lang), "args": m.group(3).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\[(.+?)\]\s*=\s*(.+)", s)
    if m:
        return ("arr_set_idx", {"var": m.group(1), "idx": m.group(2).strip(), "val": m.group(3).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*\[(.*)\]", s)
    if m:
        return ("arr_create", {"var": m.group(1), "items": m.group(2).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)", s)
    if m:
        return ("set_call_fn", {"var": m.group(1), "name": m.group(2), "args": m.group(3).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)", s)
    if m:
        return ("set_var", {"var": m.group(1), "val": m.group(2).strip()})
    m = _re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)", s)
    if m:
        return ("call_fn", {"name": m.group(1), "args": m.group(2).strip()})
    return ("comment", {"text": s})


class Easco2Studio:
    SNAP_DIST_X = 48
    SNAP_DIST_Y = 34
    MIN_ZOOM = 0.35
    MAX_ZOOM = 2.0

    def __init__(self, root):
        self.root = root
        cfg = load_studio_config()
        self.lang = cfg["lang"]
        self.theme_mode = cfg["theme"]
        self.precision = cfg["precision"]
        self.time_limit = cfg["time_limit"]
        self.root.geometry("1360x800")

        self.blocks = {}
        self._next_id = 1
        self.current_file_path = None
        self._selected_cat = "control"
        self._active_right_tab = "out"

        self._drag_uid = None
        self._drag_ox = 0
        self._drag_oy = 0
        self._snap_preview = None
        self._inline_entry = None

        self.zoom = 1.0
        self.pan_x = 0.0
        self.pan_y = 0.0
        self._panning = False
        self._pan_start_sx = 0
        self._pan_start_sy = 0
        self._pan_orig_x = 0.0
        self._pan_orig_y = 0.0
        self._space_held = False
        self._minimap_bounds = None
        self._highlight_uid = None

        self._build_ui()
        self._load_default_program()
        self.apply_theme_and_lang()
        self.relayout_and_redraw()

    def lp(self):
        return get_lang_pack(self.lang)

    def is_rtl(self):
        return self.lp()["dir"] == "rtl"

    def w2s(self, wx, wy):
        return wx * self.zoom + self.pan_x, wy * self.zoom + self.pan_y

    def s2w(self, sx, sy):
        return (sx - self.pan_x) / self.zoom, (sy - self.pan_y) / self.zoom

    def _make_tool_btn(self, parent, icon_kind, label_text, bg_col, fg_col, cmd, padx=8, dark_fg=None):
        frm = tk.Frame(parent, bg=bg_col, cursor="hand2", padx=padx, pady=5)
        frm.pack(side=tk.LEFT, padx=3)
        ic = create_vector_icon(frm, icon_kind, bg_col, size=17) if icon_kind else None
        lbl = tk.Label(frm, text=label_text, bg=bg_col, fg=fg_col, font=("Segoe UI", 9, "bold"))
        if self.is_rtl():
            lbl.pack(side=tk.LEFT, padx=(0, 4))
            if ic:
                ic.pack(side=tk.LEFT)
        else:
            if ic:
                ic.pack(side=tk.LEFT, padx=(0, 4))
            lbl.pack(side=tk.LEFT)
        frm._cmd = cmd
        for w in (frm, lbl) + ((ic,) if ic else ()):
            w.bind("<Button-1>", lambda e, c=cmd: c())
        if not hasattr(self, "_tool_btns"):
            self._tool_btns = []
        self._tool_btns.append((frm, ic, lbl, dark_fg or fg_col, icon_kind))
        return frm, ic, lbl

    def _style_tool_btn(self, frm, ic, lbl, dark_fg, icon_kind, th):
        if self.theme_mode == "dark":
            b_bg = th["btn_bg"]
            t_fg = dark_fg
            hi_bg = "#334155"
            hi_w = 1
        else:
            b_bg = "#ffffff"
            t_fg = "#0f172a"
            hi_bg = "#cbd5e1"
            hi_w = 1
        frm.configure(bg=b_bg, highlightbackground=hi_bg, highlightthickness=hi_w)
        lbl.configure(bg=b_bg, fg=t_fg)
        cmd = getattr(frm, "_cmd", None)
        new_ic = ic
        if ic is not None:
            ic.destroy()
            new_ic = create_vector_icon(frm, icon_kind, b_bg, size=17)
            if self.is_rtl():
                lbl.pack_forget()
                lbl.pack(side=tk.LEFT, padx=(0, 4))
                new_ic.pack(side=tk.LEFT)
            else:
                lbl.pack_forget()
                new_ic.pack(side=tk.LEFT, padx=(0, 4))
                lbl.pack(side=tk.LEFT)
        for w in (frm, lbl) + ((new_ic,) if new_ic else ()):
            w.unbind("<Button-1>")
            if callable(cmd):
                w.bind("<Button-1>", lambda e, c=cmd: c())
        return new_ic

    def _build_ui(self):
        self.top_bar = tk.Frame(self.root, bg="#141821", padx=8, pady=5)
        self.top_bar.pack(fill=tk.X)

        self.left_tools = tk.Frame(self.top_bar, bg="#141821")
        self.right_tools = tk.Frame(self.top_bar, bg="#141821")
        self.left_tools.pack(side=tk.LEFT)
        self.right_tools.pack(side=tk.RIGHT)

        self.run_btn_frame, self.flag_icon, self.lbl_run = self._make_tool_btn(
            self.left_tools, "flag", "F5", "#14532d", "#dcfce7", self.run_program, padx=9
        )
        self.lbl_run.configure(font=("Segoe UI", 9, "bold"))
        _, _, self.lbl_open = self._make_tool_btn(self.left_tools, "open", "Open", "#212836", "#fde68a", self.open_ecm_file)
        _, _, self.lbl_save = self._make_tool_btn(self.left_tools, "save", "Save", "#212836", "#7dd3fc", self.save_ecm_file)
        _, _, self.lbl_clear = self._make_tool_btn(self.left_tools, "clear", "Clear", "#212836", "#e2e8f0", self.clear_all)
        _, _, self.lbl_tidy = self._make_tool_btn(self.left_tools, "tidy", "Tidy", "#212836", "#6ee7b7", self.auto_arrange_workspace)
        _, _, self.lbl_search = self._make_tool_btn(self.left_tools, "search", "Find", "#212836", "#fde047", self.open_search_dialog)

        self.fn_btn_frame, _, self.lbl_fn = self._make_tool_btn(self.left_tools, "func", "ƒ", "#212836", "#f9a8d4", lambda: None)
        for w in [self.fn_btn_frame] + list(self.fn_btn_frame.winfo_children()):
            w.unbind("<Button-1>")
            w.bind("<Button-1>", self._open_function_picker)

        self.zoom_bar = tk.Frame(self.left_tools, bg="#1e2533", padx=4, pady=2)
        self.zoom_bar.pack(side=tk.LEFT, padx=(8, 2))
        self.btn_z_out = tk.Label(self.zoom_bar, text=" − ", bg="#2d3545", fg="#f8fafc", font=("Segoe UI", 10, "bold"), cursor="hand2", padx=5, pady=2)
        self.btn_z_out.pack(side=tk.LEFT, padx=1)
        self.btn_z_out.bind("<Button-1>", lambda e: self.change_zoom(-0.15))
        self.lbl_zoom = tk.Label(self.zoom_bar, text="100%", bg="#1e2533", fg="#93c5fd", font=("Segoe UI", 9, "bold"), width=5, cursor="hand2")
        self.lbl_zoom.pack(side=tk.LEFT, padx=2)
        self.lbl_zoom.bind("<Button-1>", lambda e: self.reset_zoom())
        self.btn_z_in = tk.Label(self.zoom_bar, text=" + ", bg="#2d3545", fg="#f8fafc", font=("Segoe UI", 10, "bold"), cursor="hand2", padx=5, pady=2)
        self.btn_z_in.pack(side=tk.LEFT, padx=1)
        self.btn_z_in.bind("<Button-1>", lambda e: self.change_zoom(0.15))
        _, _, self.lbl_fit = self._make_tool_btn(self.zoom_bar, "fit", "Fit", "#2d3545", "#ddd6fe", self.fit_all_blocks, padx=5)
        self.lbl_fit.configure(font=("Segoe UI", 8, "bold"))

        _, _, self.lbl_setting = self._make_tool_btn(self.right_tools, "setting", "Settings", "#212836", "#e2e8f0", self.open_setting_dialog)
        _, _, self.lbl_guide = self._make_tool_btn(self.right_tools, "guide", "Guide", "#212836", "#bae6fd", self.open_guide_dialog)

        self.main_body = tk.Frame(self.root, bg="#0f131a")
        self.main_body.pack(fill=tk.BOTH, expand=True, padx=6, pady=6)

        self.left_area = tk.Frame(self.main_body, bg="#131720")
        self.right_panel = tk.Frame(self.main_body, bg="#141821", width=390)
        self.right_panel.pack_propagate(False)

        self.cat_rail = tk.Frame(self.left_area, bg="#131720", width=136)
        self.cat_rail.pack_propagate(False)

        self._cat_items = {}
        for cid, col in CATEGORIES:
            row = tk.Frame(self.cat_rail, bg="#131720", cursor="hand2", padx=7, pady=8)
            row.pack(fill=tk.X, pady=1)
            ic = create_vector_icon(row, cid, "#131720", size=17)
            lbl = tk.Label(row, text=cid, bg="#131720", fg="#cbd5e1", font=("Segoe UI", 9, "bold"))
            ic.pack(side=tk.LEFT, padx=(0, 6))
            lbl.pack(side=tk.LEFT, fill=tk.X, expand=True)
            for w in (row, ic, lbl):
                w.bind("<Button-1>", lambda e, c=cid: self.select_category(c))
            self._cat_items[cid] = (row, ic, lbl, col)

        # Thanh lấy khối trực quan rộng rãi, có cả thanh cuộn ngang và dọc để không bao giờ bị cắt chữ
        self.palette_outer = tk.Frame(self.left_area, bg="#171c26", width=350)
        self.palette_outer.pack_propagate(False)
        self._pal_canvas = tk.Canvas(self.palette_outer, bg="#171c26", highlightthickness=0)
        pal_vsb = tk.Scrollbar(self.palette_outer, orient=tk.VERTICAL, command=self._pal_canvas.yview)
        pal_hsb = tk.Scrollbar(self.palette_outer, orient=tk.HORIZONTAL, command=self._pal_canvas.xview)
        self._pal_canvas.configure(yscrollcommand=pal_vsb.set, xscrollcommand=pal_hsb.set)
        pal_hsb.pack(side=tk.BOTTOM, fill=tk.X)
        pal_vsb.pack(side=tk.RIGHT, fill=tk.Y)
        self._pal_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self._pal_canvas.bind("<MouseWheel>", lambda e: self._pal_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units"))
        self._pal_canvas.bind("<Shift-MouseWheel>", lambda e: self._pal_canvas.xview_scroll(int(-1 * (e.delta / 120)), "units"))

        self.canvas_wrap = tk.Frame(self.left_area, bg="#0f131a")
        self.canvas = tk.Canvas(self.canvas_wrap, bg="#0f131a", highlightthickness=0)
        self.hbar = tk.Scrollbar(self.canvas_wrap, orient=tk.HORIZONTAL, command=self._on_hbar_scroll)
        self.vbar = tk.Scrollbar(self.canvas_wrap, orient=tk.VERTICAL, command=self._on_vbar_scroll)
        self.hbar.pack(side=tk.BOTTOM, fill=tk.X)
        self.vbar.pack(side=tk.RIGHT, fill=tk.Y)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        self.canvas.bind("<ButtonPress-1>", self._on_canvas_down)
        self.canvas.bind("<B1-Motion>", self._on_canvas_drag)
        self.canvas.bind("<ButtonRelease-1>", self._on_canvas_up)
        self.canvas.bind("<ButtonPress-2>", self._on_pan_start)
        self.canvas.bind("<B2-Motion>", self._on_pan_move)
        self.canvas.bind("<ButtonRelease-2>", self._on_pan_end)
        self.canvas.bind("<Button-3>", self._on_canvas_right_click)
        self.canvas.bind("<MouseWheel>", self._on_mouse_wheel)
        self.canvas.bind("<Shift-MouseWheel>", self._on_shift_wheel)
        self.canvas.bind("<Configure>", lambda e: self.redraw_canvas())

        self.root.bind("<F5>", lambda e: self.run_program())
        self.root.bind("<Control-s>", lambda e: self.save_ecm_file())
        self.root.bind("<Control-o>", lambda e: self.open_ecm_file())
        self.root.bind("<Control-f>", lambda e: self.open_search_dialog())
        self.root.bind("<Control-plus>", lambda e: self.change_zoom(0.15))
        self.root.bind("<Control-equal>", lambda e: self.change_zoom(0.15))
        self.root.bind("<Control-minus>", lambda e: self.change_zoom(-0.15))
        self.root.bind("<Control-0>", lambda e: self.reset_zoom())
        self.root.bind("<KeyPress-space>", self._on_space_down)
        self.root.bind("<KeyRelease-space>", self._on_space_up)

        tab_bar = tk.Frame(self.right_panel, bg="#12161e", padx=6, pady=5)
        tab_bar.pack(fill=tk.X)

        self.tab_out_btn = tk.Frame(tab_bar, bg="#2563eb", cursor="hand2", padx=10, pady=4)
        self.ic_tab_out = create_vector_icon(self.tab_out_btn, "out", "#2563eb", size=16)
        self.lbl_tab_out = tk.Label(self.tab_out_btn, text="Output", bg="#2563eb", fg="#ffffff", font=("Segoe UI", 9, "bold"))
        self.ic_tab_out.pack(side=tk.LEFT, padx=(0, 5))
        self.lbl_tab_out.pack(side=tk.LEFT)
        for w in (self.tab_out_btn, self.ic_tab_out, self.lbl_tab_out):
            w.bind("<Button-1>", lambda e: self.switch_right_view("out"))

        self.tab_gui_btn = tk.Frame(tab_bar, bg="#1e2533", cursor="hand2", padx=10, pady=4)
        self.ic_tab_gui = create_vector_icon(self.tab_gui_btn, "gui", "#1e2533", size=16)
        self.lbl_tab_gui = tk.Label(self.tab_gui_btn, text="Interface", bg="#1e2533", fg="#cbd5e1", font=("Segoe UI", 9, "bold"))
        self.ic_tab_gui.pack(side=tk.LEFT, padx=(0, 5))
        self.lbl_tab_gui.pack(side=tk.LEFT)
        for w in (self.tab_gui_btn, self.ic_tab_gui, self.lbl_tab_gui):
            w.bind("<Button-1>", lambda e: self.switch_right_view("gui"))

        self.tab_out_btn.pack(side=tk.LEFT, padx=2)
        self.tab_gui_btn.pack(side=tk.LEFT, padx=2)

        self.right_stack = tk.Frame(self.right_panel, bg="#0b0f15")
        self.right_stack.pack(fill=tk.BOTH, expand=True, padx=6, pady=(0, 6))

        self.out_view = tk.Frame(self.right_stack, bg="#0b0f15")
        self.out_text = scrolledtext.ScrolledText(self.out_view, font=("Segoe UI", 10), bg="#0b0f15", fg="#f1f5f9", borderwidth=0, highlightthickness=0)
        self.out_text.pack(fill=tk.BOTH, expand=True, padx=6, pady=6)
        self.out_text.tag_configure("err", foreground="#ff4d4d")

        self.gui_view = tk.Frame(self.right_stack, bg="#0f131a")
        self._reset_gui_placeholder()
        self.switch_right_view("out")

    def _reset_gui_placeholder(self):
        for ch in self.gui_view.winfo_children():
            ch.destroy()
        th = THEMES[self.theme_mode]
        lp = self.lp()
        tk.Label(
            self.gui_view,
            text=lp["gui_ph"],
            bg=th["canvas_bg"],
            fg="#64748b",
            font=("Segoe UI", 9),
            justify=tk.CENTER,
        ).pack(expand=True)

    def switch_right_view(self, view_name):
        self._active_right_tab = view_name
        th = THEMES[self.theme_mode]
        if view_name == "out":
            self.gui_view.pack_forget()
            self.out_view.pack(fill=tk.BOTH, expand=True)
            self._set_tab_style(self.tab_out_btn, self.ic_tab_out, self.lbl_tab_out, True, th)
            self._set_tab_style(self.tab_gui_btn, self.ic_tab_gui, self.lbl_tab_gui, False, th)
        else:
            self.out_view.pack_forget()
            self.gui_view.pack(fill=tk.BOTH, expand=True)
            self._set_tab_style(self.tab_out_btn, self.ic_tab_out, self.lbl_tab_out, False, th)
            self._set_tab_style(self.tab_gui_btn, self.ic_tab_gui, self.lbl_tab_gui, True, th)

    def _set_tab_style(self, frame, icon_c, lbl, active, th=None):
        if th is None:
            th = THEMES[self.theme_mode]
        bg = th["tab_act"] if active else th["tab_idle"]
        fg = th["tab_act_fg"] if active else th["tab_idle_fg"]
        frame.configure(bg=bg)
        icon_c.configure(bg=bg)
        lbl.configure(bg=bg, fg=fg)

    def _translate_existing_blocks_dropdowns(self):
        """Khi đổi ngôn ngữ, tự động dịch lại toàn bộ giá trị dropdown (cộng -> زائد, lên -> لأعلى...) trong các khối đang có."""
        for blk in self.blocks.values():
            for fname, val in list(blk.values.items()):
                spec_dict = ALL_SPEC_DICTS.get((blk.key, fname))
                if spec_dict is not None:
                    code = _op_code_from_label(val, spec_dict, None)
                    if code is not None:
                        blk.values[fname] = _op_label_from_code(code, spec_dict, self.lang)

    def _apply_layout_direction(self):
        for w in self.main_body.pack_slaves():
            w.pack_forget()
        for w in self.left_area.pack_slaves():
            w.pack_forget()

        if self.is_rtl():
            self.right_panel.pack(side=tk.LEFT, fill=tk.Y, padx=(0, 6))
            self.left_area.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

            self.canvas_wrap.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
            self.palette_outer.pack(side=tk.LEFT, fill=tk.Y)
            self.cat_rail.pack(side=tk.LEFT, fill=tk.Y)
        else:
            self.left_area.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
            self.right_panel.pack(side=tk.LEFT, fill=tk.Y, padx=(6, 0))

            self.cat_rail.pack(side=tk.LEFT, fill=tk.Y)
            self.palette_outer.pack(side=tk.LEFT, fill=tk.Y)
            self.canvas_wrap.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        for cid, (_, ic, lbl, _) in self._cat_items.items():
            ic.pack_forget()
            lbl.pack_forget()
            if self.is_rtl():
                lbl.configure(anchor="e")
                lbl.pack(side=tk.LEFT, fill=tk.X, expand=True)
                ic.pack(side=tk.LEFT, padx=(6, 0))
            else:
                lbl.configure(anchor="w")
                ic.pack(side=tk.LEFT, padx=(0, 6))
                lbl.pack(side=tk.LEFT, fill=tk.X, expand=True)

    def apply_theme_and_lang(self):
        th = THEMES[self.theme_mode]
        lp = self.lp()
        file_tag = (" — " + _os.path.basename(self.current_file_path)) if self.current_file_path else ""
        self.root.title(lp["title"] + file_tag)

        self.main_body.configure(bg=th["canvas_bg"])
        self.top_bar.configure(bg=th["top_bg"])
        self.left_tools.configure(bg=th["top_bg"])
        self.right_tools.configure(bg=th["top_bg"])
        self.right_panel.configure(bg=th["panel_bg"])
        self.out_text.configure(bg=th["out_bg"], fg=th["out_fg"])
        self.gui_view.configure(bg=th["canvas_bg"])
        self._pal_canvas.configure(bg=th["pal_bg"])

        btn_texts = {
            id(self.lbl_open): lp["open"],
            id(self.lbl_save): lp["save"],
            id(self.lbl_clear): lp["clear"],
            id(self.lbl_tidy): lp["tidy"],
            id(self.lbl_search): lp["search"],
            id(self.lbl_fn): lp["fn_menu"],
            id(self.lbl_fit): lp["fit"],
            id(self.lbl_setting): lp["setting"],
            id(self.lbl_guide): lp["guide"],
        }
        updated_btns = []
        for frm, ic, lbl, dark_fg, kind in getattr(self, "_tool_btns", []):
            if id(lbl) in btn_texts:
                lbl.configure(text=btn_texts[id(lbl)])
            new_ic = self._style_tool_btn(frm, ic, lbl, dark_fg, kind, th)
            updated_btns.append((frm, new_ic, lbl, dark_fg, kind))
        if updated_btns:
            self._tool_btns = updated_btns

        z_bg = "#1e2533" if self.theme_mode == "dark" else "#cbd5e1"
        z_step_bg = "#2d3545" if self.theme_mode == "dark" else "#ffffff"
        z_step_fg = "#f8fafc" if self.theme_mode == "dark" else "#0f172a"
        z_pct_fg = "#93c5fd" if self.theme_mode == "dark" else "#0f172a"
        self.zoom_bar.configure(bg=z_bg)
        self.btn_z_out.configure(bg=z_step_bg, fg=z_step_fg)
        self.lbl_zoom.configure(bg=z_bg, fg=z_pct_fg)
        self.btn_z_in.configure(bg=z_step_bg, fg=z_step_fg)
        self.lbl_tab_out.configure(text=lp["tab_out"])
        self.lbl_tab_gui.configure(text=lp["tab_gui"])

        self._translate_existing_blocks_dropdowns()
        self._apply_layout_direction()
        self.select_category(self._selected_cat)
        self.switch_right_view(self._active_right_tab)

    def open_setting_dialog(self):
        th = THEMES[self.theme_mode]
        lp = self.lp()

        dlg = tk.Toplevel(self.root)
        dlg.title(lp["setting"])
        dlg.geometry("420x370")
        dlg.resizable(False, False)
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.configure(bg=th["dlg_bg"])

        tk.Label(dlg, text=lp["theme_lbl"], bg=th["dlg_bg"], fg=th["dlg_fg"], font=("Segoe UI", 9, "bold"), anchor="w").pack(fill=tk.X, padx=16, pady=(12, 4))
        theme_var = tk.StringVar(value=self.theme_mode)
        t_row = tk.Frame(dlg, bg=th["dlg_bg"])
        t_row.pack(fill=tk.X, padx=16)
        for val, lbl_t in [("dark", lp["dark_lbl"]), ("light", lp["light_lbl"])]:
            tk.Radiobutton(
                t_row, text=lbl_t, variable=theme_var, value=val,
                bg=th["dlg_bg"], fg=th["dlg_fg"], selectcolor=th["entry_bg"],
                activebackground=th["dlg_bg"], activeforeground=th["dlg_fg"],
            ).pack(side=tk.LEFT, padx=(0, 16))

        tk.Label(dlg, text=lp["lang_lbl"], bg=th["dlg_bg"], fg=th["dlg_fg"], font=("Segoe UI", 9, "bold"), anchor="w").pack(fill=tk.X, padx=16, pady=(10, 4))
        code_to_item = {code: (code + " - " + row[0]) for code, row in LANG_40.items()}
        item_to_code = {v: k for k, v in code_to_item.items()}
        lang_combo = ttk.Combobox(dlg, values=list(code_to_item.values()), state="readonly", font=("Segoe UI", 9))
        lang_combo.set(code_to_item.get(self.lang, code_to_item["vi"]))
        lang_combo.pack(fill=tk.X, padx=16)

        tk.Label(dlg, text=lp["prec_lbl"], bg=th["dlg_bg"], fg=th["dlg_fg"], font=("Segoe UI", 9, "bold"), anchor="w").pack(fill=tk.X, padx=16, pady=(10, 2))
        ent_prec = tk.Entry(dlg, font=("Segoe UI", 10), bg=th["entry_bg"], fg=th["entry_fg"])
        ent_prec.insert(0, str(self.precision))
        ent_prec.pack(fill=tk.X, padx=16)

        tk.Label(dlg, text=lp["tle_lbl"], bg=th["dlg_bg"], fg=th["dlg_fg"], font=("Segoe UI", 9, "bold"), anchor="w").pack(fill=tk.X, padx=16, pady=(8, 2))
        ent_tle = tk.Entry(dlg, font=("Segoe UI", 10), bg=th["entry_bg"], fg=th["entry_fg"])
        ent_tle.insert(0, str(self.time_limit))
        ent_tle.pack(fill=tk.X, padx=16)

        def save_cfg():
            try:
                p = int(ent_prec.get().strip())
                t = float(ent_tle.get().strip())
                if p < 1 or t <= 0:
                    raise ValueError()
            except ValueError:
                messagebox.showwarning(lp["title"], "prec >= 1, TLE > 0", parent=dlg)
                return
            self.theme_mode = theme_var.get()
            self.lang = item_to_code.get(lang_combo.get(), "vi")
            self.precision = p
            self.time_limit = t
            save_studio_config({
                "lang": self.lang,
                "theme": self.theme_mode,
                "precision": self.precision,
                "time_limit": self.time_limit,
            })
            self.apply_theme_and_lang()
            self.relayout_and_redraw()
            dlg.destroy()

        tk.Button(
            dlg, text=lp["apply"], bg="#2563eb", fg="#ffffff",
            font=("Segoe UI", 9, "bold"), relief=tk.FLAT, padx=18, pady=5, command=save_cfg
        ).pack(pady=14)

    def open_guide_dialog(self):
        th = THEMES[self.theme_mode]
        lp = self.lp()
        dlg = tk.Toplevel(self.root)
        dlg.title(lp["guide"])
        dlg.geometry("540x270")
        dlg.resizable(False, False)
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.configure(bg=th["dlg_bg"])
        txt = (
            "Easco- 2.1\n\n"
            "• F5: Run  |  Ctrl+S: Save (.ecm)  |  Ctrl+O: Open (.ecm)  |  Ctrl+F: Search\n"
            "• Ctrl + Wheel: Zoom  |  Space + Drag: Pan  |  Click ▾: Choose operation"
        )
        tk.Label(dlg, text=txt, bg=th["dlg_bg"], fg=th["dlg_fg"], font=("Segoe UI", 9), justify=tk.LEFT, anchor="nw", padx=16, pady=14).pack(fill=tk.BOTH, expand=True)
        tk.Button(dlg, text=lp["close"], bg="#2563eb", fg="#ffffff", font=("Segoe UI", 9, "bold"), relief=tk.FLAT, padx=16, pady=4, command=dlg.destroy).pack(pady=(0, 12))

    def _on_space_down(self, event=None):
        if self._inline_entry is None:
            self._space_held = True
            self.canvas.configure(cursor="fleur")

    def _on_space_up(self, event=None):
        self._space_held = False
        if not self._panning:
            self.canvas.configure(cursor="")

    def _on_pan_start(self, event):
        self._close_inline_editor()
        self._panning = True
        self._pan_start_sx, self._pan_start_sy = event.x, event.y
        self._pan_orig_x, self._pan_orig_y = self.pan_x, self.pan_y
        self.canvas.configure(cursor="fleur")

    def _on_pan_move(self, event):
        if not self._panning:
            return
        self.pan_x = self._pan_orig_x + (event.x - self._pan_start_sx)
        self.pan_y = self._pan_orig_y + (event.y - self._pan_start_sy)
        self.redraw_canvas()

    def _on_pan_end(self, event=None):
        self._panning = False
        if not self._space_held:
            self.canvas.configure(cursor="")

    def change_zoom(self, delta, anchor_sx=None, anchor_sy=None):
        self._close_inline_editor()
        old_z = self.zoom
        new_z = max(self.MIN_ZOOM, min(self.MAX_ZOOM, round(old_z + delta, 2)))
        if new_z == old_z:
            return
        if anchor_sx is None:
            anchor_sx = max(100, self.canvas.winfo_width() / 2)
        if anchor_sy is None:
            anchor_sy = max(100, self.canvas.winfo_height() / 2)
        wx = (anchor_sx - self.pan_x) / old_z
        wy = (anchor_sy - self.pan_y) / old_z
        self.zoom = new_z
        self.pan_x = anchor_sx - wx * new_z
        self.pan_y = anchor_sy - wy * new_z
        self.lbl_zoom.configure(text=str(int(round(self.zoom * 100))) + "%")
        self.redraw_canvas()

    def reset_zoom(self):
        self._close_inline_editor()
        self.zoom, self.pan_x, self.pan_y = 1.0, 0.0, 0.0
        self.lbl_zoom.configure(text="100%")
        self.redraw_canvas()

    def _world_bounding_box(self):
        if not self.blocks:
            return (0, 0, 600, 500)
        return (
            min(b.x for b in self.blocks.values()),
            min(b.y for b in self.blocks.values()),
            max(b.x + b.width for b in self.blocks.values()),
            max(b.y + b.height for b in self.blocks.values()),
        )

    def fit_all_blocks(self):
        self._close_inline_editor()
        if not self.blocks:
            self.reset_zoom()
            return
        cw = max(240, self.canvas.winfo_width() - 36)
        ch = max(240, self.canvas.winfo_height() - 36)
        min_x, min_y, max_x, max_y = self._world_bounding_box()
        z = max(self.MIN_ZOOM, min(self.MAX_ZOOM, round(min(cw / max(120, max_x - min_x + 40), ch / max(120, max_y - min_y + 40), 1.15), 2)))
        self.zoom = z
        self.pan_x = 20 - min_x * z
        self.pan_y = 20 - min_y * z
        self.lbl_zoom.configure(text=str(int(round(self.zoom * 100))) + "%")
        self.redraw_canvas()

    def _on_mouse_wheel(self, event):
        if self._inline_entry is not None:
            return
        if event.state & 0x0004:
            self.change_zoom(0.1 if event.delta > 0 else -0.1, anchor_sx=event.x, anchor_sy=event.y)
        else:
            self.pan_y += (42 if event.delta > 0 else -42)
            self.redraw_canvas()

    def _on_shift_wheel(self, event):
        if self._inline_entry is not None:
            return
        self.pan_x += (48 if event.delta > 0 else -48)
        self.redraw_canvas()

    def _on_hbar_scroll(self, action, *args):
        min_x, _, max_x, _ = self._world_bounding_box()
        span = max(800, (max_x - min_x + 400) * self.zoom)
        if action == "moveto":
            self.pan_x = -(min_x * self.zoom - 60 + float(args[0]) * span)
        elif action == "scroll":
            self.pan_x -= int(args[0]) * 60
        self.redraw_canvas()

    def _on_vbar_scroll(self, action, *args):
        _, min_y, _, max_y = self._world_bounding_box()
        span = max(800, (max_y - min_y + 400) * self.zoom)
        if action == "moveto":
            self.pan_y = -(min_y * self.zoom - 60 + float(args[0]) * span)
        elif action == "scroll":
            self.pan_y -= int(args[0]) * 60
        self.redraw_canvas()

    def _update_scrollbars(self):
        cw, ch = max(1, self.canvas.winfo_width()), max(1, self.canvas.winfo_height())
        min_x, min_y, max_x, max_y = self._world_bounding_box()
        w_left, w_right = min(min_x * self.zoom - 120, -self.pan_x), max(max_x * self.zoom + 240, -self.pan_x + cw)
        w_top, w_bot = min(min_y * self.zoom - 120, -self.pan_y), max(max_y * self.zoom + 240, -self.pan_y + ch)
        span_x, span_y = max(1.0, w_right - w_left), max(1.0, w_bot - w_top)
        self.hbar.set(max(0.0, min(1.0, (-self.pan_x - w_left) / span_x)), max(0.0, min(1.0, (-self.pan_x + cw - w_left) / span_x)))
        self.vbar.set(max(0.0, min(1.0, (-self.pan_y - w_top) / span_y)), max(0.0, min(1.0, (-self.pan_y + ch - w_top) / span_y)))

    def auto_arrange_workspace(self):
        self._close_inline_editor()
        roots = sorted(
            [b for b in self.blocks.values() if b.parent_uid is None and self._prev_of(b.uid) is None],
            key=lambda b: (0 if b.key == "when_start" else 1, getattr(b, "_order", b.uid), b.x, b.y),
        )
        cur_x, cur_y, col_max_w, max_col_h = 40, 28, 0, 720
        for r in roots:
            chain_h = self._layout_chain(r.uid, cur_x, cur_y, parent_uid=None)
            sub_uids = self._subtree_uids(r.uid)
            chain_w = max((self.blocks[u].width for u in sub_uids if u in self.blocks), default=240)
            if cur_y > 28 and (cur_y + chain_h) > max_col_h:
                cur_x += col_max_w + 55
                cur_y = 28
                col_max_w = 0
                chain_h = self._layout_chain(r.uid, cur_x, cur_y, parent_uid=None)
            col_max_w = max(col_max_w, chain_w)
            cur_y += chain_h + 28
        self.redraw_canvas()

    def open_search_dialog(self):
        if self._inline_entry is not None:
            return
        lp = self.lp()
        kw = simpledialog.askstring(lp["search"], lp["input_prompt"], parent=self.root)
        if not kw:
            return
        q = kw.strip().lower()
        for b in self.blocks.values():
            hay = " ".join([b.key] + [str(v) for v in b.values.values()]).lower()
            if q in hay:
                self._focus_block(b.uid)
                return
        messagebox.showinfo(lp["title"], lp["not_found"], parent=self.root)

    def _defined_functions(self):
        fns = []
        for b in self.blocks.values():
            if b.key == "define_fn":
                fn_name = b.values.get("name", "").strip()
                params = b.values.get("params", "").strip()
                if fn_name:
                    fns.append((b.uid, fn_name, params))
        return fns

    def _open_function_picker(self, event):
        lp = self.lp()
        menu = tk.Menu(self.root, tearoff=0)
        fns = self._defined_functions()
        if not fns:
            menu.add_command(label=lp["fn_menu"], state=tk.DISABLED)
        else:
            for uid, fn_name, params in fns:
                menu.add_command(label=lp["fn_menu"] + ": " + fn_name + "()", command=lambda u=uid: self._focus_block(u))
                sample_args = ", ".join("0" for _ in params.split(",") if _.strip())
                menu.add_command(label=lp["b_call"] + " " + fn_name + "()", command=lambda n=fn_name, a=sample_args: self.spawn_block("call_fn", {"name": n, "args": a}))
                menu.add_separator()
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()

    def _focus_block(self, uid):
        blk = self.blocks.get(uid)
        if not blk:
            return
        p_uid = blk.parent_uid
        while p_uid is not None and p_uid in self.blocks:
            self.blocks[p_uid].collapsed = False
            p_uid = self.blocks[p_uid].parent_uid
        self.relayout_and_redraw()
        cw, ch = max(200, self.canvas.winfo_width()), max(200, self.canvas.winfo_height())
        self.pan_x = cw / 2 - (blk.x + blk.width / 2) * self.zoom
        self.pan_y = ch / 2 - (blk.y + blk.height / 2) * self.zoom
        self._highlight_uid = uid
        self.redraw_canvas()

    def _draw_palette_visual_block(self, item, py):
        th = THEMES[self.theme_mode]
        col = item["color"]
        shape = item["shape"]
        parts = item["parts"]
        defaults = item["defaults"]
        icon_kind = item.get("icon", "math")

        w = 46
        for p in parts:
            if isinstance(p, tuple):
                val_s = str(defaults.get(p[0], p[1]))
                is_dd = _dropdown_choices_for(item["key"], p[0], self.lang) is not None
                w += max(42, len(val_s) * 8 + (24 if is_dd else 14)) + 5
            else:
                w += len(p) * 8 + 4
        w = max(245, w)
        h = 42 if shape == "hat" else (58 if shape == "c_block" else 38)
        px = 12

        tag = "pal_blk:" + item["key"]
        sh_pts = _build_rounded_block_poly(px + 2, py + 3, w, h, shape, z=1.0, collapsed=False, inner_h=12)
        self._pal_canvas.create_polygon(sh_pts, fill=th["shadow"], outline="", tags=(tag,))
        pts = _build_rounded_block_poly(px, py, w, h, shape, z=1.0, collapsed=False, inner_h=12)
        self._pal_canvas.create_polygon(pts, fill=col, outline=_shade_hex(col, 1.35), width=1.3, tags=(tag,))

        text_y = py + (26 if shape == "hat" else 19)
        cur_x = px + 16
        _draw_inline_block_icon(self._pal_canvas, cur_x + 4, text_y, icon_kind, z=1.0, tags=(tag,))
        cur_x += 18

        for p in parts:
            if isinstance(p, tuple):
                fname, fdef = p
                val_str = str(defaults.get(fname, fdef))
                is_dd = _dropdown_choices_for(item["key"], fname, self.lang) is not None
                disp_str = (val_str + " ▾") if is_dd else val_str
                box_w = max(42, len(disp_str) * 8 + 14)
                _draw_pill_box(
                    self._pal_canvas, cur_x, text_y - 11, cur_x + box_w, text_y + 11,
                    fill="#fef9c3" if is_dd else "#ffffff",
                    outline="#0f172a", width=1.0, tags=(tag,)
                )
                self._pal_canvas.create_text(
                    cur_x + box_w / 2, text_y, text=disp_str,
                    fill="#0f172a", font=("Segoe UI", 9, "bold"), tags=(tag,)
                )
                cur_x += box_w + 5
            else:
                tid = self._pal_canvas.create_text(
                    cur_x, text_y, text=p, fill="#ffffff",
                    font=("Segoe UI", 9, "bold"), anchor="w", tags=(tag,)
                )
                bbox = self._pal_canvas.bbox(tid)
                cur_x = (bbox[2] + 3) if bbox else (cur_x + len(p) * 8 + 3)

        self._pal_canvas.tag_bind(tag, "<ButtonPress-1>", lambda e, k=item["key"]: self._on_palette_drag_start(e, k))
        self._pal_canvas.tag_bind(tag, "<B1-Motion>", self._on_palette_drag_move)
        self._pal_canvas.tag_bind(tag, "<ButtonRelease-1>", self._on_palette_drag_end)
        return h, w

    def select_category(self, cat):
        self._selected_cat = cat
        th = THEMES[self.theme_mode]
        cmap = CAT_FRIENDLY.get(self.lang, CAT_FRIENDLY["en"])
        self.cat_rail.configure(bg=th["rail_bg"])
        for cid, (row, ic, lbl, _) in self._cat_items.items():
            bg = th["rail_act"] if cid == cat else th["rail_bg"]
            fg = th["btn_fg"] if cid == cat else th["rail_fg"]
            lbl.configure(text=cmap.get(cid, cid))
            row.configure(bg=bg)
            ic.configure(bg=bg)
            lbl.configure(bg=bg, fg=fg)

        self._pal_canvas.delete("all")
        cur_y = 12
        max_w = 330
        for item in build_block_catalog(self.lang):
            if item["cat"] != cat:
                continue
            bh, bw = self._draw_palette_visual_block(item, cur_y)
            cur_y += bh + 12
            max_w = max(max_w, bw + 28)
        self._pal_canvas.configure(scrollregion=(0, 0, max_w, cur_y + 12))

    def create_block(self, key, values=None, x=45, y=30):
        uid = self._next_id
        self._next_id += 1
        blk = VisualBlock(uid=uid, key=key, values=values, x=x, y=y)
        self.blocks[uid] = blk
        return blk

    def spawn_block(self, key, values=None):
        self._close_inline_editor()
        roots = [b for b in self.blocks.values() if b.parent_uid is None and self._prev_of(b.uid) is None]
        if roots:
            tail = roots[0]
            while tail.next_uid is not None and tail.next_uid in self.blocks:
                tail = self.blocks[tail.next_uid]
            new_blk = self.create_block(key, values=values, x=tail.x, y=tail.y + tail.height)
            tail.next_uid = new_blk.uid
        else:
            wx, wy = self.s2w(45, 28 + len(self.blocks) * 46)
            self.create_block(key, values=values, x=wx, y=wy)
        self.relayout_and_redraw()

    def _load_default_program(self):
        op_plus = _op_label_from_code("+", MATH_OPS_SPEC, self.lang)
        op_root = _op_label_from_code("root", MATH_OPS_SPEC, self.lang)
        b0 = self.create_block("when_start", x=45, y=26)
        b1 = self.create_block("set_var", {"var": "x", "val": "25"})
        b2 = self.create_block("var_op_calc", {"var": "x", "op": op_plus, "val": "2"})
        b3 = self.create_block("var_op_calc", {"var": "x", "op": op_root, "val": "3"})
        b4 = self.create_block("print", {"val": "x"})
        b0.next_uid, b1.next_uid, b2.next_uid, b3.next_uid = b1.uid, b2.uid, b3.uid, b4.uid

    def clear_all(self):
        self._close_inline_editor()
        self.blocks.clear()
        self.reset_zoom()

    def _prev_of(self, uid):
        for b in self.blocks.values():
            if b.next_uid == uid:
                return b
        return None

    def _sync_tree_parents(self):
        for b in self.blocks.values():
            if b.shape == "c_block":
                cur = b.first_child_uid
                while cur is not None and cur in self.blocks:
                    cb = self.blocks[cur]
                    cb.parent_uid = b.uid
                    cur = cb.next_uid
        child_set = set()
        for b in self.blocks.values():
            if b.shape == "c_block":
                cur = b.first_child_uid
                while cur is not None and cur in self.blocks:
                    child_set.add(cur)
                    cur = self.blocks[cur].next_uid
        for uid, b in self.blocks.items():
            if uid not in child_set:
                b.parent_uid = None

    def _detach_block(self, uid, keep_chain=True):
        blk = self.blocks.get(uid)
        if not blk:
            return
        prev_b = self._prev_of(uid)
        old_next = blk.next_uid
        old_parent_uid = blk.parent_uid
        self._last_detached = (uid, old_parent_uid, prev_b.uid if prev_b else None, blk.x, blk.y)

        if prev_b:
            prev_b.next_uid = None if keep_chain else old_next
            if not keep_chain and old_next is not None and old_next in self.blocks:
                self.blocks[old_next].parent_uid = prev_b.parent_uid
        elif old_parent_uid is not None and old_parent_uid in self.blocks:
            parent_b = self.blocks[old_parent_uid]
            if parent_b.first_child_uid == uid:
                parent_b.first_child_uid = None if keep_chain else old_next
                if not keep_chain and old_next is not None and old_next in self.blocks:
                    self.blocks[old_next].parent_uid = parent_b.uid

        blk.parent_uid = None
        if not keep_chain:
            blk.next_uid = None
        self._sync_tree_parents()

    def _on_palette_drag_start(self, event, block_key):
        self._close_inline_editor()
        self._palette_drag_key = block_key
        self._palette_drag_uid = None
        self._palette_drag_moved = False
        self._palette_press_x = event.x_root
        self._palette_press_y = event.y_root

    def _on_palette_drag_move(self, event):
        if getattr(self, "_palette_drag_key", None) is None:
            return
        if not self._palette_drag_moved:
            if abs(event.x_root - self._palette_press_x) < 6 and abs(event.y_root - self._palette_press_y) < 6:
                return
            self._palette_drag_moved = True
            cx = event.x_root - self.canvas.winfo_rootx()
            cy = event.y_root - self.canvas.winfo_rooty()
            wx, wy = self.s2w(max(20, cx), max(20, cy))
            new_b = self.create_block(self._palette_drag_key, x=wx, y=wy)
            self._palette_drag_uid = new_b.uid
            self._drag_uid = new_b.uid
            self._drag_ox = new_b.width * 0.35
            self._drag_oy = new_b.height * 0.5
        if self._palette_drag_uid is not None and self._palette_drag_uid in self.blocks:
            cx = event.x_root - self.canvas.winfo_rootx()
            cy = event.y_root - self.canvas.winfo_rooty()
            wx, wy = self.s2w(cx, cy)
            blk = self.blocks[self._palette_drag_uid]
            blk.x, blk.y = wx - self._drag_ox, wy - self._drag_oy
            self._layout_chain(blk.uid, blk.x, blk.y, parent_uid=None)
            snap = self._find_snap_target(blk)
            self._snap_preview = (snap[2], snap[3], snap[4]) if snap else None
            self.redraw_canvas()

    def _on_palette_drag_end(self, event):
        if getattr(self, "_palette_drag_key", None) is None:
            return
        uid = getattr(self, "_palette_drag_uid", None)
        moved = getattr(self, "_palette_drag_moved", False)
        self._palette_drag_key = None
        self._palette_drag_uid = None
        self._palette_drag_moved = False
        if not moved or uid is None or uid not in self.blocks:
            self._snap_preview = None
            return
        cx = event.x_root - self.canvas.winfo_rootx()
        cy = event.y_root - self.canvas.winfo_rooty()
        wx, wy = self.s2w(cx, cy)
        blk = self.blocks[uid]
        blk.x, blk.y = wx - self._drag_ox, wy - self._drag_oy
        self._drag_uid = uid
        class _Ev:
            pass
        self._on_canvas_up(_Ev())

    def _subtree_uids(self, uid):
        visited, stack = set(), [uid]
        while stack:
            cur = stack.pop()
            if cur is None or cur in visited or cur not in self.blocks:
                continue
            visited.add(cur)
            b = self.blocks[cur]
            if b.first_child_uid is not None:
                stack.append(b.first_child_uid)
            if b.next_uid is not None:
                stack.append(b.next_uid)
        return visited

    def _visible_uids(self):
        vis = set()
        roots = [b for b in self.blocks.values() if b.parent_uid is None and self._prev_of(b.uid) is None]
        stack = [r.uid for r in roots]
        while stack:
            cur = stack.pop()
            if cur is None or cur in vis or cur not in self.blocks:
                continue
            vis.add(cur)
            b = self.blocks[cur]
            if b.shape == "c_block" and not b.collapsed and b.first_child_uid is not None:
                stack.append(b.first_child_uid)
            if b.next_uid is not None:
                stack.append(b.next_uid)
        return vis

    def _measure_block_header_width(self, blk):
        w = 56 if blk.shape == "c_block" else 46
        for p in blk.parts(self.lang):
            if isinstance(p, tuple):
                val_s = str(blk.values.get(p[0], ""))
                is_dd = _dropdown_choices_for(blk.key, p[0], self.lang) is not None
                w += max(42, len(val_s) * 8 + (24 if is_dd else 14)) + 6
            else:
                w += len(p) * 8 + 4
        return max(230, w)

    def _layout_chain(self, start_uid, x, y, parent_uid=None):
        cur_uid, cur_y, total_h = start_uid, y, 0
        while cur_uid is not None and cur_uid in self.blocks:
            b = self.blocks[cur_uid]
            b.x, b.y, b.parent_uid = x, cur_y, parent_uid
            header_w = self._measure_block_header_width(b)
            if b.shape == "c_block":
                header_h = 38
                if b.collapsed:
                    b.inner_height = 0
                    b.width, b.height = max(header_w, 250), header_h
                else:
                    footer_h = 22
                    if b.first_child_uid is not None and b.first_child_uid in self.blocks:
                        child_h = self._layout_chain(b.first_child_uid, x + 26, cur_y + header_h, parent_uid=b.uid)
                        b.inner_height = max(32, child_h)
                    else:
                        b.inner_height = 32
                    b.width, b.height = max(header_w, 250), header_h + b.inner_height + footer_h
            else:
                b.width = header_w
                b.height = 42 if b.shape == "hat" else 38
                b.inner_height = 0
            cur_y += b.height
            total_h += b.height
            cur_uid = b.next_uid
        return total_h

    def relayout_and_redraw(self):
        self._sync_tree_parents()
        roots = [b for b in self.blocks.values() if b.parent_uid is None and self._prev_of(b.uid) is None]
        for r in roots:
            self._layout_chain(r.uid, r.x, r.y, parent_uid=None)
        self.redraw_canvas()

    def _block_polygon_points(self, blk, dx=0, dy=0):
        z = self.zoom
        x = (blk.x + dx) * z + self.pan_x
        y = (blk.y + dy) * z + self.pan_y
        w, h = blk.width * z, blk.height * z
        return _build_rounded_block_poly(x, y, w, h, blk.shape, z=z, collapsed=blk.collapsed, inner_h=blk.inner_height)

    def _draw_single_block(self, blk):
        z = self.zoom
        th = THEMES[self.theme_mode]
        col = blk.color
        border_col = "#fde047" if blk.uid == self._highlight_uid else _shade_hex(col, 1.38)
        bw = 2.5 if blk.uid == self._highlight_uid else 1.4
        self.canvas.create_polygon(self._block_polygon_points(blk, dx=2, dy=3), fill=th["shadow"], outline="")
        self.canvas.create_polygon(self._block_polygon_points(blk), fill=col, outline=border_col, width=bw)
        if z < 0.48:
            return
        font_sz = max(7, int(round(9 * z)))
        text_y = (blk.y + (26 if blk.shape == "hat" else (19 if blk.shape == "c_block" else blk.height / 2))) * z + self.pan_y
        cur_x = (blk.x + 14) * z + self.pan_x
        if blk.shape == "c_block":
            self.canvas.create_text(cur_x + 4 * z, text_y, text="▶" if blk.collapsed else "▼", fill="#fef08a", font=("Segoe UI", max(7, font_sz), "bold"), tags=("collapse_toggle", "toggle:" + str(blk.uid)))
            cur_x += 16 * z

        # Biểu tượng nhỏ trực quan trên từng khối
        _draw_inline_block_icon(self.canvas, cur_x + 6 * z, text_y, blk.icon_kind, z=z)
        cur_x += 19 * z

        for part in blk.parts(self.lang):
            if isinstance(part, tuple):
                field_name, _ = part
                val_str = str(blk.values.get(field_name, ""))
                is_dd = _dropdown_choices_for(blk.key, field_name, self.lang) is not None
                disp_str = (val_str + " ▾") if is_dd else val_str
                box_w, box_h = max(42, len(disp_str) * 8 + 14) * z, 23 * z
                bx1, by1, bx2, by2 = cur_x, text_y - box_h / 2, cur_x + box_w, text_y + box_h / 2
                tag_f = "field:" + str(blk.uid) + ":" + field_name
                _draw_pill_box(
                    self.canvas, bx1, by1, bx2, by2,
                    fill="#fef9c3" if is_dd else "#ffffff",
                    outline="#0f172a", width=1.1,
                    tags=("inline_field", tag_f),
                )
                self.canvas.create_text(
                    (bx1 + bx2) / 2, text_y, text=disp_str,
                    fill="#0f172a", font=("Segoe UI", font_sz, "bold"),
                    tags=("inline_field", tag_f),
                )
                cur_x += box_w + 5 * z
            else:
                tid = self.canvas.create_text(cur_x, text_y, text=part, fill="#ffffff", font=("Segoe UI", font_sz, "bold"), anchor="w")
                bbox = self.canvas.bbox(tid)
                cur_x = (bbox[2] + 3 * z) if bbox else (cur_x + len(part) * 8 * z + 3 * z)
        if blk.shape == "c_block" and blk.collapsed:
            cnt = len(self._subtree_uids(blk.first_child_uid)) if blk.first_child_uid else 0
            self.canvas.create_text(cur_x + 6 * z, text_y, text="[" + str(cnt) + "]", fill="#fde047", font=("Segoe UI", max(7, font_sz - 1), "bold"), anchor="w")

    def _draw_dot_grid(self):
        th = THEMES[self.theme_mode]
        cw, ch = max(400, self.canvas.winfo_width()), max(400, self.canvas.winfo_height())
        step = max(14, int(round(24 * self.zoom)))
        for gx in range(int(self.pan_x) % step, cw, step):
            for gy in range(int(self.pan_y) % step, ch, step):
                self.canvas.create_oval(gx, gy, gx + 2, gy + 2, fill=th["dot"], outline="")

    def _draw_minimap(self):
        """Bản đồ thu nhỏ chi tiết, sắc nét với thanh tiêu đề, khối bo tròn, khe lồng nhau và khung nhìn động."""
        cw, ch = self.canvas.winfo_width(), self.canvas.winfo_height()
        if cw < 320 or ch < 260 or not self.blocks:
            self._minimap_bounds = None
            return
        th = THEMES[self.theme_mode]
        mw, mh = 186, 134
        hdr_h = 18
        mx1, my1 = cw - mw - 14, ch - mh - 14
        mx2, my2 = mx1 + mw, my1 + mh

        bg_map = "#0b0f17" if self.theme_mode == "dark" else "#e2e8f0"
        hdr_bg = "#1e293b" if self.theme_mode == "dark" else "#cbd5e1"
        hdr_fg = "#94a3b8" if self.theme_mode == "dark" else "#334155"
        bdr_col = "#334155" if self.theme_mode == "dark" else "#94a3b8"

        self.canvas.create_rectangle(mx1 + 2, my1 + 3, mx2 + 2, my2 + 3, fill=th["shadow"], outline="", tags=("minimap",))
        self.canvas.create_rectangle(mx1, my1, mx2, my2, fill=bg_map, outline=bdr_col, width=1.4, tags=("minimap",))
        self.canvas.create_rectangle(mx1, my1, mx2, my1 + hdr_h, fill=hdr_bg, outline="", tags=("minimap",))
        self.canvas.create_text(mx1 + 8, my1 + hdr_h / 2, text="MAP • " + str(len(self.blocks)), fill=hdr_fg, font=("Segoe UI", 7, "bold"), anchor="w", tags=("minimap",))
        self.canvas.create_text(mx2 - 8, my1 + hdr_h / 2, text=str(int(round(self.zoom * 100))) + "%", fill="#38bdf8" if self.theme_mode == "dark" else "#2563eb", font=("Segoe UI", 7, "bold"), anchor="e", tags=("minimap",))

        min_x, min_y, max_x, max_y = self._world_bounding_box()
        world_w = max(560.0, (max_x - min_x) + 140.0)
        world_h = max(440.0, (max_y - min_y) + 140.0)
        w0_x, w0_y = min_x - 50.0, min_y - 50.0
        inner_y1 = my1 + hdr_h + 4
        inner_h = mh - hdr_h - 8
        inner_w = mw - 12
        scale = min(inner_w / world_w, inner_h / world_h)

        # Vẽ từng khối chi tiết: khối C-block vẽ cả đầu, thân dọc và chân; khối thường vẽ thanh bo kèm vạch trắng tượng trưng cho ô giá trị
        for uid in self._visible_uids():
            b = self.blocks.get(uid)
            if not b:
                continue
            bx1 = mx1 + 6 + (b.x - w0_x) * scale
            by1 = inner_y1 + (b.y - w0_y) * scale
            bw_m = max(8.0, b.width * scale)
            bh_m = max(3.5, b.height * scale)
            if b.shape == "c_block" and not b.collapsed:
                hh_m = max(3.5, 38 * scale)
                fh_m = max(2.5, 22 * scale)
                arm_m = max(3.0, 24 * scale)
                self.canvas.create_rectangle(bx1, by1, bx1 + bw_m, by1 + hh_m, fill=b.color, outline="", tags=("minimap",))
                self.canvas.create_rectangle(bx1, by1, bx1 + arm_m, by1 + bh_m, fill=b.color, outline="", tags=("minimap",))
                self.canvas.create_rectangle(bx1, by1 + bh_m - fh_m, bx1 + bw_m, by1 + bh_m, fill=b.color, outline="", tags=("minimap",))
            else:
                self.canvas.create_rectangle(bx1, by1, bx1 + bw_m, by1 + bh_m, fill=b.color, outline=_shade_hex(b.color, 1.25), width=0.6, tags=("minimap",))
                if bh_m >= 4.5 and bw_m >= 16:
                    self.canvas.create_oval(bx1 + 2.5, by1 + bh_m * 0.28, bx1 + 2.5 + bh_m * 0.44, by1 + bh_m * 0.72, fill="#ffffff", outline="", tags=("minimap",))
                    if b.values:
                        self.canvas.create_rectangle(bx1 + bw_m * 0.45, by1 + bh_m * 0.25, bx1 + bw_m * 0.72, by1 + bh_m * 0.75, fill="#f8fafc", outline="", tags=("minimap",))

        vx1_w, vy1_w = self.s2w(0, 0)
        vx2_w, vy2_w = self.s2w(cw, ch)
        self.canvas.create_rectangle(
            max(mx1 + 2, mx1 + 6 + (vx1_w - w0_x) * scale),
            max(inner_y1, inner_y1 + (vy1_w - w0_y) * scale),
            min(mx2 - 2, mx1 + 6 + (vx2_w - w0_x) * scale),
            min(my2 - 2, inner_y1 + (vy2_w - w0_y) * scale),
            outline="#facc15", width=1.5, tags=("minimap",),
        )
        self._minimap_bounds = (mx1, my1, mx2, my2, w0_x, w0_y, scale)

    def _jump_from_minimap(self, sx, sy):
        if not self._minimap_bounds:
            return
        mx1, my1, _, _, w0_x, w0_y, scale = self._minimap_bounds
        wx, wy = w0_x + (sx - mx1 - 6) / scale, w0_y + (sy - (my1 + 22)) / scale
        self.pan_x = max(200, self.canvas.winfo_width()) / 2 - wx * self.zoom
        self.pan_y = max(200, self.canvas.winfo_height()) / 2 - wy * self.zoom
        self.redraw_canvas()

    def redraw_canvas(self):
        th = THEMES[self.theme_mode]
        self.canvas.configure(bg=th["canvas_bg"])
        self.canvas.delete("all")
        self._draw_dot_grid()
        vis_set = self._visible_uids()
        dragging_set = self._subtree_uids(self._drag_uid) if self._drag_uid is not None else set()
        for uid in vis_set:
            if uid not in dragging_set and uid in self.blocks:
                self._draw_single_block(self.blocks[uid])
        if self._snap_preview is not None:
            sx_w, sy_w, sw_w = self._snap_preview
            sx, sy = self.w2s(sx_w, sy_w)
            self.canvas.create_rectangle(sx, sy - 3, sx + sw_w * self.zoom, sy + 4, fill="#fde047", outline="#facc15")
        for uid in self._ordered_visible_subtree(self._drag_uid):
            if uid in self.blocks:
                self._draw_single_block(self.blocks[uid])
        self._draw_minimap()
        self._update_scrollbars()

    def _ordered_visible_subtree(self, root_uid):
        res, cur = [], root_uid
        while cur is not None and cur in self.blocks:
            res.append(cur)
            b = self.blocks[cur]
            if b.shape == "c_block" and not b.collapsed and b.first_child_uid is not None:
                res.extend(self._ordered_visible_subtree(b.first_child_uid))
            cur = b.next_uid
        return res

    def _hit_test_block(self, wx, wy):
        vis_set = self._visible_uids()
        for blk in reversed(list(self.blocks.values())):
            if blk.uid not in vis_set:
                continue
            if blk.shape == "c_block" and not blk.collapsed:
                if (blk.x <= wx <= blk.x + blk.width and blk.y <= wy <= blk.y + 38) or (blk.x <= wx <= blk.x + 24 and blk.y <= wy <= blk.y + blk.height) or (blk.x <= wx <= blk.x + blk.width and (blk.y + blk.height - 22) <= wy <= blk.y + blk.height):
                    return blk
            elif blk.x <= wx <= blk.x + blk.width and blk.y <= wy <= blk.y + blk.height:
                return blk
        return None

    def _on_canvas_down(self, event):
        self._close_inline_editor()
        self._highlight_uid = None
        if self._minimap_bounds:
            mx1, my1, mx2, my2, _, _, _ = self._minimap_bounds
            if mx1 <= event.x <= mx2 and my1 <= event.y <= my2:
                self._jump_from_minimap(event.x, event.y)
                return
        if self._space_held:
            self._on_pan_start(event)
            return
        for it in reversed(self.canvas.find_overlapping(event.x - 2, event.y - 2, event.x + 2, event.y + 2)):
            for tg in self.canvas.gettags(it):
                if tg.startswith("toggle:"):
                    self._toggle_collapse_block(int(tg.split(":", 1)[1]))
                    return
                if tg.startswith("field:"):
                    _, uid_s, field_name = tg.split(":", 2)
                    self._open_inline_editor(int(uid_s), field_name)
                    return
        wx, wy = self.s2w(event.x, event.y)
        blk = self._hit_test_block(wx, wy)
        if blk:
            self._detach_block(blk.uid, keep_chain=True)
            self._drag_uid = blk.uid
            self._drag_ox = wx - blk.x
            self._drag_oy = wy - blk.y
            self.relayout_and_redraw()
        else:
            self._on_pan_start(event)

    def _find_snap_target(self, drag_blk):
        if drag_blk.shape == "hat":
            return None
        ld = getattr(self, "_last_detached", None)
        block_old_snap = False
        if ld and ld[0] == drag_blk.uid:
            dist_moved = ((drag_blk.x - ld[3]) ** 2 + (drag_blk.y - ld[4]) ** 2) ** 0.5
            if dist_moved < 36:
                block_old_snap = True
        dragging_set = self._subtree_uids(drag_blk.uid)
        vis_set = self._visible_uids()
        snap_x = max(95, self.SNAP_DIST_X * 1.9)
        snap_y = max(46, self.SNAP_DIST_Y * 1.35)
        best, best_dist = None, 999999
        for other in self.blocks.values():
            if other.uid in dragging_set or other.uid not in vis_set:
                continue
            if block_old_snap and ld and other.uid in (ld[1], ld[2]):
                continue
            if other.shape == "c_block" and not other.collapsed:
                tx, ty = other.x + 26, other.y + 38
                dx, dy = abs(drag_blk.x - tx), abs(drag_blk.y - ty)
                if dx <= snap_x and dy <= snap_y and (dx + dy) < best_dist:
                    best_dist = dx + dy
                    best = ("inside_c", other.uid, tx, ty, max(160, other.width - 26))
                if other.first_child_uid is not None and other.first_child_uid in self.blocks:
                    last_c = self.blocks[other.first_child_uid]
                    while last_c.next_uid is not None and last_c.next_uid in self.blocks and last_c.next_uid not in dragging_set:
                        last_c = self.blocks[last_c.next_uid]
                    etx, ety = last_c.x, last_c.y + last_c.height
                    edx, edy = abs(drag_blk.x - etx), abs(drag_blk.y - ety)
                    if edx <= snap_x and edy <= snap_y and (edx + edy) < best_dist:
                        best_dist = edx + edy
                        best = ("after", last_c.uid, etx, ety, last_c.width)
            if other.shape != "hat" and other.key != "when_start":
                btx, bty = other.x, other.y
                bdx, bdy = abs(drag_blk.x - btx), abs(drag_blk.y - bty)
                if bdx <= snap_x and bdy <= (snap_y * 0.75) and (bdx + bdy) < best_dist:
                    best_dist = bdx + bdy
                    best = ("before", other.uid, btx, bty, other.width)
            tx, ty = other.x, other.y + other.height
            is_hat_target = (other.shape == "hat" or other.key == "when_start")
            eff_sx = max(snap_x, 150) if is_hat_target else snap_x
            eff_sy = max(snap_y, 78) if is_hat_target else snap_y
            dx, dy = abs(drag_blk.x - tx), abs(drag_blk.y - ty)
            if dx <= eff_sx and dy <= eff_sy and (dx + dy) < best_dist:
                best_dist = dx + dy
                best = ("after", other.uid, tx, ty, other.width)
        return best

    def _on_canvas_drag(self, event):
        if self._panning:
            self._on_pan_move(event)
            return
        if self._drag_uid is None or self._drag_uid not in self.blocks:
            return
        wx, wy = self.s2w(event.x, event.y)
        blk = self.blocks[self._drag_uid]
        old_x, old_y = blk.x, blk.y
        new_x, new_y = wx - self._drag_ox, wy - self._drag_oy
        dx_move, dy_move = new_x - old_x, new_y - old_y
        for uid in self._subtree_uids(blk.uid):
            if uid != blk.uid and uid in self.blocks:
                sb = self.blocks[uid]
                sb.x += dx_move
                sb.y += dy_move
        blk.x, blk.y = new_x, new_y
        self._layout_chain(blk.uid, blk.x, blk.y, parent_uid=blk.parent_uid)
        snap = self._find_snap_target(blk)
        self._snap_preview = (snap[2], snap[3], snap[4]) if snap else None
        self.redraw_canvas()

    def _on_canvas_up(self, event):
        if self._panning:
            self._on_pan_end(event)
            return
        if self._drag_uid is None:
            return
        blk = self.blocks.get(self._drag_uid)
        snap = self._find_snap_target(blk) if blk else None
        self._snap_preview = None
        self._drag_uid = None
        if blk and snap:
            mode, target_uid, _, _, _ = snap
            target = self.blocks.get(target_uid)
            if target:
                if mode == "inside_c":
                    old_first = target.first_child_uid
                    target.first_child_uid = blk.uid
                    blk.parent_uid = target.uid
                    if old_first is not None and old_first in self.blocks and old_first != blk.uid:
                        tail = blk
                        while tail.next_uid is not None and tail.next_uid in self.blocks:
                            tail = self.blocks[tail.next_uid]
                        tail.next_uid = old_first
                        self.blocks[old_first].parent_uid = target.uid
                elif mode == "before":
                    prev_target = self._prev_of(target.uid)
                    blk.parent_uid = target.parent_uid
                    if prev_target is not None:
                        prev_target.next_uid = blk.uid
                    elif target.parent_uid is not None and target.parent_uid in self.blocks:
                        p_blk = self.blocks[target.parent_uid]
                        if p_blk.first_child_uid == target.uid:
                            p_blk.first_child_uid = blk.uid
                    tail = blk
                    while tail.next_uid is not None and tail.next_uid in self.blocks:
                        tail = self.blocks[tail.next_uid]
                    tail.next_uid = target.uid
                elif mode == "after":
                    old_next = target.next_uid
                    target.next_uid = blk.uid
                    blk.parent_uid = target.parent_uid
                    if old_next is not None:
                        tail = blk
                        while tail.next_uid is not None and tail.next_uid in self.blocks:
                            tail = self.blocks[tail.next_uid]
                        tail.next_uid = old_next
        self._sync_tree_parents()
        for b in self.blocks.values():
            if b.parent_uid is None and self._prev_of(b.uid) is None:
                b._order = int(max(0, b.x) // 260) * 100000 + int(b.y)
        self.relayout_and_redraw()

    def _toggle_collapse_block(self, uid):
        blk = self.blocks.get(uid)
        if blk and blk.shape == "c_block":
            blk.collapsed = not blk.collapsed
            self.relayout_and_redraw()

    def _open_inline_editor(self, uid, field_name):
        blk = self.blocks.get(uid)
        if not blk:
            return
        items = self.canvas.find_withtag("field:" + str(uid) + ":" + field_name)
        if not items:
            return
        bbox = self.canvas.bbox(items[0])
        if not bbox:
            return
        x1, y1, x2, y2 = bbox

        choices = _dropdown_choices_for(blk.key, field_name, self.lang)
        if choices:
            menu = tk.Menu(self.root, tearoff=0, font=("Segoe UI", 9, "bold"))
            for ch in choices:
                menu.add_command(
                    label=ch,
                    command=lambda val=ch: self._apply_dropdown_choice(blk, field_name, val),
                )
            rx = self.canvas.winfo_rootx() + int(x1)
            ry = self.canvas.winfo_rooty() + int(y2)
            try:
                menu.tk_popup(rx, ry)
            finally:
                menu.grab_release()
            return

        ent = tk.Entry(self.canvas, font=("Segoe UI", max(8, int(round(9 * self.zoom))), "bold"), bg="#ffffff", fg="#0f172a", bd=1)
        ent.insert(0, str(blk.values.get(field_name, "")))
        ent.select_range(0, tk.END)
        ent.place(x=x1, y=y1, width=max(56, x2 - x1 + 14), height=max(20, y2 - y1))
        ent.focus_set()

        def commit(event=None):
            if self._inline_entry is None:
                return
            blk.values[field_name] = ent.get()
            self._close_inline_editor()
            self.relayout_and_redraw()

        ent.bind("<Return>", commit)
        ent.bind("<FocusOut>", commit)
        ent.bind("<Escape>", lambda e: self._close_inline_editor())
        self._inline_entry = ent

    def _apply_dropdown_choice(self, blk, field_name, val):
        blk.values[field_name] = val
        self.relayout_and_redraw()

    def _close_inline_editor(self):
        if self._inline_entry is not None:
            try:
                self._inline_entry.destroy()
            except Exception:
                pass
            self._inline_entry = None

    def _on_canvas_right_click(self, event):
        self._close_inline_editor()
        wx, wy = self.s2w(event.x, event.y)
        blk = self._hit_test_block(wx, wy)
        if not blk:
            return
        lp = self.lp()
        cmap = CAT_FRIENDLY.get(self.lang, CAT_FRIENDLY["en"])
        menu = tk.Menu(self.root, tearoff=0)
        switch_menu = tk.Menu(menu, tearoff=0)
        for item in build_block_catalog(self.lang):
            if item["key"] == blk.key or item["shape"] != blk.shape:
                continue
            preview = "".join(("[" + p[1] + "]") if isinstance(p, tuple) else p for p in item["parts"])
            switch_menu.add_command(label=cmap.get(item["cat"], item["cat"]) + ": " + preview, command=lambda new_k=item["key"], target_b=blk: self._switch_block_type(target_b, new_k))
        menu.add_cascade(label=lp["ctx_switch"], menu=switch_menu)
        if blk.shape == "c_block":
            menu.add_command(label=lp["ctx_collapse"], command=lambda u=blk.uid: self._toggle_collapse_block(u))
        menu.add_separator()
        menu.add_command(label=lp["ctx_dup"], command=lambda target_b=blk: self._duplicate_block(target_b))
        menu.add_command(label=lp["ctx_del"], command=lambda target_b=blk: self._delete_single_block(target_b))
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()

    def _switch_block_type(self, blk, new_key):
        old_vals = dict(blk.values)
        new_spec = {it["key"]: it for it in build_block_catalog(self.lang)}[new_key]
        blk.key = new_key
        blk.values = dict(new_spec["defaults"])
        for k in blk.values:
            if k in old_vals and old_vals[k]:
                blk.values[k] = old_vals[k]
        self.relayout_and_redraw()

    def _duplicate_block(self, blk):
        self.create_block(blk.key, values=dict(blk.values), x=blk.x + 28, y=blk.y + 28)
        self.relayout_and_redraw()

    def _delete_single_block(self, blk):
        prev_b = self._prev_of(blk.uid)
        if prev_b:
            prev_b.next_uid = blk.next_uid
        if blk.parent_uid is not None:
            parent_b = self.blocks.get(blk.parent_uid)
            if parent_b and parent_b.first_child_uid == blk.uid:
                parent_b.first_child_uid = blk.next_uid
        if blk.next_uid is not None and blk.next_uid in self.blocks:
            self.blocks[blk.next_uid].parent_uid = blk.parent_uid
        if blk.first_child_uid is not None:
            for cid in self._subtree_uids(blk.first_child_uid):
                self.blocks.pop(cid, None)
        self.blocks.pop(blk.uid, None)
        self.relayout_and_redraw()

    def _parse_block_tree(self, lines, start_idx=0, base_indent=0):
        i, n = start_idx, len(lines)
        head_uid, tail_uid = None, None
        while i < n:
            raw = lines[i].replace("\t", "    ")
            stripped = raw.strip()
            if not stripped or stripped == "// pass":
                i += 1
                continue
            indent = len(raw) - len(raw.lstrip(" "))
            if indent < base_indent:
                break
            key, vals = parse_easco_line_to_block(stripped, lang=self.lang)
            blk = self.create_block(key, values=vals)
            if head_uid is None:
                head_uid = blk.uid
            if tail_uid is not None:
                self.blocks[tail_uid].next_uid = blk.uid
            tail_uid = blk.uid
            i += 1
            if blk.shape == "c_block" and i < n:
                child_start = i
                while i < n:
                    sub_raw = lines[i].replace("\t", "    ")
                    if not sub_raw.strip():
                        i += 1
                        continue
                    if (len(sub_raw) - len(sub_raw.lstrip(" "))) > indent:
                        i += 1
                    else:
                        break
                child_head, _ = self._parse_block_tree(lines[child_start:i], start_idx=0, base_indent=indent + 4)
                if child_head is not None:
                    blk.first_child_uid = child_head
                    cur_c = child_head
                    while cur_c is not None and cur_c in self.blocks:
                        self.blocks[cur_c].parent_uid = blk.uid
                        cur_c = self.blocks[cur_c].next_uid
        return head_uid, i

    def load_blocks_from_easco_code(self, source_code):
        self._close_inline_editor()
        self.blocks.clear()
        self._next_id = 1
        lines = [ln for ln in source_code.splitlines() if not _re.fullmatch(r"\s*#\s*(?:math|GUI|os|sound|time|control)\s*", ln)]
        clusters, cur, in_indented = [], [], False
        for ln in lines:
            raw = ln.replace("\t", "    ")
            stripped = raw.strip()
            if not stripped:
                if in_indented:
                    cur.append(ln)
                elif cur:
                    clusters.append(cur)
                    cur = []
                continue
            indent = len(raw) - len(raw.lstrip(" "))
            if indent == 0 and in_indented:
                if cur:
                    clusters.append(cur)
                    cur = []
                in_indented = False
            if indent > 0 or stripped.endswith(":"):
                in_indented = True
            cur.append(ln)
        if cur:
            clusters.append(cur)
        for cl in clusters:
            self._parse_block_tree(cl, start_idx=0, base_indent=0)
        self.auto_arrange_workspace()
        self.fit_all_blocks()

    def save_ecm_file(self):
        self._close_inline_editor()
        lp = self.lp()
        code_text = self.build_easco_code()
        path = self.current_file_path
        if not path:
            path = filedialog.asksaveasfilename(
                defaultextension=".ecm", initialfile="chuong_trinh.ecm",
                filetypes=[("Easco- 2.1 files (*.ecm)", "*.ecm"), ("Easco files (*.ec)", "*.ec"), ("All files", "*.*")],
                parent=self.root,
            )
        if not path:
            return
        if not path.lower().endswith((".ecm", ".ec")):
            path += ".ecm"
        with open(path, "w", encoding="utf-8") as f:
            f.write(code_text)
        self.current_file_path = path
        self.root.title(lp["title"] + " — " + _os.path.basename(path))
        self._append_output("[✓] " + lp["saved_msg"] + ": " + _os.path.basename(path))

    def open_ecm_file(self):
        self._close_inline_editor()
        lp = self.lp()
        path = filedialog.askopenfilename(
            filetypes=[("Easco- 2.1 files (*.ecm)", "*.ecm"), ("Easco files (*.ec)", "*.ec"), ("All files", "*.*")],
            parent=self.root,
        )
        if not path:
            return
        with open(path, "r", encoding="utf-8") as f:
            code_text = f.read()
        self.current_file_path = path
        self.load_blocks_from_easco_code(code_text)
        self.root.title(lp["title"] + " — " + _os.path.basename(path))

    def _emit_chain_code(self, start_uid, indent_level=0):
        lines, cur = [], start_uid
        while cur is not None and cur in self.blocks:
            b = self.blocks[cur]
            lines.append(block_to_easco_line(b, indent_level=indent_level))
            if b.shape == "c_block":
                if b.first_child_uid is not None and b.first_child_uid in self.blocks:
                    lines.extend(self._emit_chain_code(b.first_child_uid, indent_level=indent_level + 1))
                else:
                    lines.append("    " * (indent_level + 1) + "// pass")
            cur = b.next_uid
        return lines

    def _emit_detached_code(self, start_uid, indent_level=0):
        lines, cur = [], start_uid
        pad = "    " * indent_level
        while cur is not None and cur in self.blocks:
            b = self.blocks[cur]
            lines.append(pad + "// [tháo rời] " + block_to_easco_line(b, indent_level=0).lstrip())
            if b.shape == "c_block" and b.first_child_uid is not None and b.first_child_uid in self.blocks:
                lines.extend(self._emit_detached_code(b.first_child_uid, indent_level=indent_level + 1))
            cur = b.next_uid
        return lines

    def build_easco_code(self):
        roots = sorted(
            [b for b in self.blocks.values() if b.parent_uid is None and self._prev_of(b.uid) is None],
            key=lambda b: (0 if b.key == "when_start" else 1, getattr(b, "_order", b.uid), b.x, b.y),
        )
        active_lines = []
        detached_lines = []
        for r in roots:
            if r.key == "when_start":
                if active_lines:
                    active_lines.append("")
                active_lines.extend(self._emit_chain_code(r.uid, indent_level=0))
            else:
                if detached_lines:
                    detached_lines.append("")
                detached_lines.extend(self._emit_detached_code(r.uid, indent_level=0))

        raw_active = "\n".join(active_lines)
        auto_headers = []
        for lib_name, pat in [
            ("math", r"\bmath\."),
            ("GUI", r"\bGUI\."),
            ("control", r"\bcontrol\."),
            ("sound", r"\bsound\."),
            ("time", r"\btime\."),
            ("os", r"\bos\."),
        ]:
            if _re.search(pat, raw_active):
                auto_headers.append("#" + lib_name)

        all_lines = auto_headers + active_lines
        if detached_lines:
            if all_lines:
                all_lines.append("")
            all_lines.extend(detached_lines)
        return "\n".join(all_lines) + ("\n" if all_lines else "")

    def _append_output(self, msg, is_err=False):
        self.out_text.insert(tk.END, str(msg) + "\n", "err" if is_err else "")
        self.out_text.see(tk.END)

    def _ask_input(self, prompt=""):
        lp = self.lp()
        return simpledialog.askstring(lp["input_title"], prompt or lp["input_prompt"], parent=self.root)

    def run_program(self):
        self._close_inline_editor()
        src = self.build_easco_code()
        self.out_text.delete("1.0", tk.END)
        self._reset_gui_placeholder()
        self.switch_right_view("out")

        interp = _SelfEascoInterpreter(
            out_cb=lambda m: self._append_output(m, is_err=str(m).startswith("[!]")),
            in_cb=self._ask_input,
            gui_stage=self.gui_view,
            on_gui_created=lambda: self.switch_right_view("gui"),
            time_limit=self.time_limit,
            precision=self.precision,
        )
        interp.run(src)


if __name__ == "__main__":
    root = tk.Tk()
    Easco2Studio(root)
    root.mainloop()
