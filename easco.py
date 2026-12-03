import bisect
from decimal import Decimal, InvalidOperation, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_UP, getcontext
import json
import math as _pymath
import os as _pyos
import platform
import re
import subprocess
import sys
import time as _pytime
import tkinter as tk
from tkinter import filedialog, messagebox, scrolledtext, simpledialog, ttk

try:
    import winsound as _winsound
except ImportError:
    _winsound = None

DEFAULT_PREC = 28
DEFAULT_TIME_LIMIT_SEC = 10.0
getcontext().prec = DEFAULT_PREC

CONFIG_FILE = _pyos.path.join(_pyos.path.expanduser("~"), ".easco_ide_config.json")


def load_ide_config():
    default_cfg = {"theme_mode": "dark", "lang": "vi"}
    try:
        if _pyos.path.exists(CONFIG_FILE):
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                if data.get("theme_mode") in ("dark", "light"):
                    default_cfg["theme_mode"] = data["theme_mode"]
                if data.get("lang") in ("en", "vi"):
                    default_cfg["lang"] = data["lang"]
    except Exception:
        pass
    return default_cfg


def save_ide_config(cfg):
    try:
        with open(CONFIG_FILE, "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


LANG_TEXT = {
    "en": {
        "open": "Open",
        "save": "Save",
        "run": "Run (F5)",
        "new_tab": "+ Tab",
        "close_tab": "x Tab",
        "theme_light": "Theme: Light",
        "theme_dark": "Theme: Dark",
        "setting": "Setting",
        "file_lbl": "File:",
        "untitled": "untitled",
        "output_lbl": "Output:",
        "input_title": "Input",
        "input_prompt": "Enter value:",
        "saved_title": "Easco IDE",
        "saved_msg": "File saved.",
        "setting_title": "Setting",
        "lang_label": "Language:",
        "close": "Close",
        "tle": "Line {line}: TLE (Time Limit Exceeded > {sec}s)",
        "div_zero": "Line {line}: Cannot divide by zero",
        "undefined": "Line {line}: Unknown name: {msg}",
        "lib_not_imported": "Line {line}: Library '#{lib}' is not imported! Add '#{lib}' at the top of your code.",
        "expr_fail": "Line {line}: Invalid expression '{expr}': {msg}",
        "syntax_fail": "Line {line}: Invalid syntax '{stmt}'",
        "invalid_prec": "Line {line}: Precision must be a positive integer (>= 1), got '{val}'",
        "index_err": "Line {line}: Index out of range: {msg}",
        "type_err": "Line {line}: Type error: {msg}",
        "value_err": "Line {line}: Value error: {msg}",
        "math_err": "Line {line}: Math error: {msg}",
        "runtime_err": "Line {line}: Runtime error ({kind}): {msg}",
        "line_col": "Ln {line}, Col {col}",
    },
    "vi": {
        "open": "Mở",
        "save": "Lưu",
        "run": "Chạy (F5)",
        "new_tab": "+ Tab mới",
        "close_tab": "Đóng tab",
        "theme_light": "Chế độ: Sáng",
        "theme_dark": "Chế độ: Tối",
        "setting": "Setting",
        "file_lbl": "Tệp:",
        "untitled": "untitled",
        "output_lbl": "Output:",
        "input_title": "Input",
        "input_prompt": "Nhập giá trị:",
        "saved_title": "Easco IDE",
        "saved_msg": "Đã lưu tệp.",
        "setting_title": "Setting",
        "lang_label": "Ngôn ngữ:",
        "close": "Đóng",
        "tle": "Line {line}: TLE (Time Limit Exceeded > {sec}s)",
        "div_zero": "Line {line}: Cannot divide by zero",
        "undefined": "Line {line}: Unknown name: {msg}",
        "lib_not_imported": "Line {line}: Library '#{lib}' is not imported! Add '#{lib}' at the top of your code.",
        "expr_fail": "Line {line}: Invalid expression '{expr}': {msg}",
        "syntax_fail": "Line {line}: Invalid syntax '{stmt}'",
        "invalid_prec": "Line {line}: Precision must be a positive integer (>= 1), got '{val}'",
        "index_err": "Line {line}: Index out of range: {msg}",
        "type_err": "Line {line}: Type error: {msg}",
        "value_err": "Line {line}: Value error: {msg}",
        "math_err": "Line {line}: Math error: {msg}",
        "runtime_err": "Line {line}: Runtime error ({kind}): {msg}",
        "line_col": "Dòng {line}, Cột {col}",
    },
}


class EascoError(Exception):
    def __init__(self, message, line=1, is_tle=False):
        super().__init__(message)
        self.line = line
        self.message = message
        self.is_tle = is_tle


class TimeLimitExceededError(EascoError):
    def __init__(self, message, line=1):
        super().__init__(message, line=line, is_tle=True)


class EascoText(str):
    """Chuỗi mở rộng của Easco hỗ trợ gọi trực tiếp .del(...) như a.del(" ")."""

    def del_(self, target):
        return EascoText(str(self).replace(str(target), ""))

    def add(self, suffix):
        return EascoText(str(self) + str(suffix))


class EascoArray(list):
    """Mảng của Easco: hỗ trợ chỉ mục số nguyên/Decimal (vd a[0], a[-1]) và in dạng '1, 2, 3'."""

    def add(self, item):
        self.append(item)
        return self

    def del_(self, target):
        if isinstance(target, Decimal):
            if target != target.to_integral_value():
                raise TypeError("Array index must be an integer")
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

    def _norm_index(self, idx):
        if isinstance(idx, slice):
            start = int(to_decimal(idx.start)) if idx.start is not None else None
            stop = int(to_decimal(idx.stop)) if idx.stop is not None else None
            step = int(to_decimal(idx.step)) if idx.step is not None else None
            return slice(start, stop, step)
        if isinstance(idx, Decimal):
            if idx != idx.to_integral_value():
                raise TypeError("Array index must be an integer")
            return int(idx)
        if isinstance(idx, int):
            return idx
        raise TypeError(f"Invalid array index type: {type(idx).__name__}")

    def __getitem__(self, idx):
        return super().__getitem__(self._norm_index(idx))

    def __setitem__(self, idx, value):
        return super().__setitem__(self._norm_index(idx), value)

    def __str__(self):
        return ", ".join(format_easco_output(x) for x in self)


def to_decimal(val, line=1):
    if isinstance(val, Decimal):
        return val
    if isinstance(val, bool):
        return Decimal(int(val))
    if isinstance(val, int):
        return Decimal(val)
    if isinstance(val, float):
        if val != val or val in (float("inf"), float("-inf")):
            raise EascoError(f"Line {line}: Non-finite float '{val}'", line=line)
        return Decimal(str(val))
    try:
        return Decimal(str(val).strip())
    except InvalidOperation as exc:
        raise EascoError(f"Line {line}: Cannot convert '{val}' to Decimal ({exc})", line=line)


def format_easco_output(val):
    if isinstance(val, EascoArray):
        return ", ".join(format_easco_output(x) for x in val)
    if isinstance(val, (list, tuple)):
        return ", ".join(format_easco_output(x) for x in val)
    if isinstance(val, Decimal):
        if not val.is_finite():
            return str(val)
        if val == 0:
            return "0"
        q = +val
        text = format(q, "f")
        if "." in text:
            text = text.rstrip("0").rstrip(".")
        return text if text != "-0" else "0"
    if isinstance(val, float):
        if val.is_integer():
            return str(int(val))
        return repr(val)
    return str(val)


def easco_round(val, step=1, mode=None, line=1):
    d_step = to_decimal(step, line=line)
    if d_step == 0:
        raise EascoError(f"Line {line}: Round step cannot be zero", line=line)
    d_abs = abs(d_step)

    if mode is not None:
        m = str(mode).strip().lower()
        if m not in ("up", "down"):
            raise EascoError(
                f"Line {line}: Round mode must be 'up' or 'down', got '{mode}'",
                line=line,
            )
        rounding_rule = ROUND_CEILING if m == "up" else ROUND_FLOOR
        if d_abs < 1:
            if isinstance(val, float):
                f_step = float(d_abs)
                units = _pymath.ceil(val / f_step) if m == "up" else _pymath.floor(val / f_step)
                return float(units * f_step)
            x = to_decimal(val, line=line)
            units = (x / d_abs).to_integral_value(rounding=rounding_rule)
            res = units * d_abs
            return res.quantize(d_abs)
        else:
            if isinstance(val, float):
                return float(_pymath.ceil(val) if m == "up" else _pymath.floor(val))
            x = to_decimal(val, line=line)
            return x.to_integral_value(rounding=rounding_rule)

    if isinstance(val, float):
        f_step = float(d_abs)
        q = val / f_step
        units = _pymath.floor(q + 0.5) if q >= 0 else _pymath.ceil(q - 0.5)
        return float(units * f_step)

    x = to_decimal(val, line=line)
    units = (x / d_abs).to_integral_value(rounding=ROUND_HALF_UP)
    res = units * d_abs
    if d_abs < 1:
        res = res.quantize(d_abs)
    return res


def _flatten_args(args, line=1):
    items = []
    for a in args:
        if isinstance(a, (EascoArray, list, tuple)):
            items.extend(a)
        else:
            items.append(a)
    if not items:
        raise EascoError(f"Line {line}: Empty collection passed to function", line=line)
    return items


def easco_min(*args, line=1):
    items = _flatten_args(args, line=line)
    best = items[0]
    for x in items[1:]:
        if x < best:
            best = x
    return best


def easco_max(*args, line=1):
    items = _flatten_args(args, line=line)
    best = items[0]
    for x in items[1:]:
        if x > best:
            best = x
    return best


def easco_avg(*args, line=1):
    items = _flatten_args(args, line=line)
    total = Decimal(0)
    has_float = False
    for x in items:
        if isinstance(x, float):
            has_float = True
        total += to_decimal(x, line=line)
    count = Decimal(len(items))
    res = total / count
    return float(res) if has_float else res


def easco_arrange(arr, reverse=False, line=1):
    if not isinstance(arr, (EascoArray, list, tuple)):
        raise EascoError(f"Line {line}: arrange() expects an array/list", line=line)
    sorted_buf = []
    for item in arr:
        bisect.insort(sorted_buf, item)
    if bool(reverse):
        sorted_buf.reverse()
    return EascoArray(sorted_buf)


class _RootIndexer:
    """Hỗ trợ cú pháp math.root[3](27) -> căn bậc 3 của 27 = 3."""

    def __init__(self, get_line_fn):
        self._get_line = get_line_fn

    def __getitem__(self, degree):
        ln = self._get_line()
        deg = to_decimal(degree, line=ln)
        if deg == 0:
            raise EascoError(f"Line {ln}: Root degree cannot be zero", line=ln)

        def _compute_root(value):
            cur_ln = self._get_line()
            val_dec = to_decimal(value, line=cur_ln)
            n = deg
            if val_dec < 0:
                if n == n.to_integral_value() and int(n) % 2 == 1:
                    res = -((-val_dec) ** (Decimal(1) / n))
                    return res
                raise EascoError(
                    f"Line {cur_ln}: Cannot take even/fractional root of negative number '{val_dec}'",
                    line=cur_ln,
                )
            if val_dec == 0:
                return Decimal(0)
            if n == n.to_integral_value() and n > 0:
                n_int = int(n)
                x = Decimal(str(float(val_dec) ** (1.0 / n_int))) if val_dec > 0 else Decimal(1)
                if x == 0:
                    x = Decimal(1)
                n_dec = Decimal(n_int)
                n_minus_1 = Decimal(n_int - 1)
                for _ in range(max(40, getcontext().prec + 15)):
                    x_next = (n_minus_1 * x + val_dec / (x ** (n_int - 1))) / n_dec
                    if x_next == x:
                        break
                    x = x_next
                return +x
            return +(val_dec ** (Decimal(1) / n))

        return _compute_root


class EascoMathLib:
    def __init__(self, get_line_fn):
        self._get_line = get_line_fn
        self.pi = Decimal("3.14159265358979323846264338327950288419716939937510")
        self.e = Decimal("2.71828182845904523536028747135266249775724709369995")
        self.root = _RootIndexer(get_line_fn)

    def squareroot(self, x):
        ln = self._get_line()
        d = to_decimal(x, line=ln)
        if d < 0:
            raise EascoError(f"Line {ln}: Cannot take squareroot of negative number '{d}'", line=ln)
        return +d.sqrt()

    def power(self, base, exp):
        ln = self._get_line()
        b = to_decimal(base, line=ln)
        e = to_decimal(exp, line=ln)
        if e == e.to_integral_value():
            return +(b ** int(e))
        return +(b ** e)

    def abs(self, x):
        return abs(to_decimal(x, line=self._get_line()))

    def floor(self, x):
        d = to_decimal(x, line=self._get_line())
        return d.to_integral_value(rounding=ROUND_FLOOR)

    def ceil(self, x):
        d = to_decimal(x, line=self._get_line())
        return d.to_integral_value(rounding=ROUND_CEILING)

    def sin(self, x):
        f = float(to_decimal(x, line=self._get_line()))
        return to_decimal(_pymath.sin(f), line=self._get_line())

    def cos(self, x):
        f = float(to_decimal(x, line=self._get_line()))
        return to_decimal(_pymath.cos(f), line=self._get_line())

    def tan(self, x):
        f = float(to_decimal(x, line=self._get_line()))
        return to_decimal(_pymath.tan(f), line=self._get_line())

    def log(self, x, base=None):
        ln = self._get_line()
        d = to_decimal(x, line=ln)
        if d <= 0:
            raise EascoError(f"Line {ln}: Logarithm input must be > 0", line=ln)
        if base is None:
            return +d.ln()
        b = to_decimal(base, line=ln)
        return +(_pymath.log(float(d), float(b)))


class EascoGuiLib:
    def __init__(self, get_line_fn, control_lib=None):
        self._get_line = get_line_fn
        self._control = control_lib
        self._windows = []
        self._canvases = []

    def alert(self, title="Easco", message=""):
        messagebox.showinfo(str(title), str(message))

    def warning(self, title="Warning", message=""):
        messagebox.showwarning(str(title), str(message))

    def error(self, title="Error", message=""):
        messagebox.showerror(str(title), str(message))

    def confirm(self, title="Confirm", message=""):
        return bool(messagebox.askyesno(str(title), str(message)))

    def prompt(self, title="Input", message="Enter value:"):
        res = simpledialog.askstring(str(title), str(message))
        return EascoText(res) if res is not None else EascoText("")

    def window(self, title="Easco Window", width=400, height=300):
        w = int(to_decimal(width, line=self._get_line()))
        h = int(to_decimal(height, line=self._get_line()))
        win = tk.Toplevel()
        win.title(str(title))
        win.geometry(f"{w}x{h}")
        self._windows.append(win)
        if self._control is not None:
            self._control.attach_window(win)
        return _EascoGuiWindow(win, self._get_line, self._control)

    def canvas(self, width=360, height=480, bg="#222222", title="Easco Canvas"):
        ln = self._get_line()
        w = int(to_decimal(width, line=ln))
        h = int(to_decimal(height, line=ln))
        if not self._windows:
            win = tk.Toplevel()
            win.title(str(title))
            win.geometry(f"{w + 24}x{h + 90}")
            self._windows.append(win)
        else:
            win = self._windows[-1]
        if self._control is not None:
            self._control.attach_window(win)
        c = tk.Canvas(win, width=w, height=h, bg=str(bg), highlightthickness=0)
        c.pack(pady=4)
        wrapper = _EascoGuiCanvas(c, self._get_line)
        self._canvases.append(wrapper)
        return wrapper


class _EascoGuiCanvas:
    def __init__(self, canvas_widget, get_line_fn):
        self._c = canvas_widget
        self._get_line = get_line_fn

    def clear(self):
        self._c.delete("all")

    def rect(self, x1, y1, x2, y2, fill="#333333", outline=""):
        ln = self._get_line()
        coords = [float(to_decimal(v, line=ln)) for v in (x1, y1, x2, y2)]
        return self._c.create_rectangle(*coords, fill=str(fill), outline=str(outline) or str(fill))

    def oval(self, x1, y1, x2, y2, fill="#ff4444", outline=""):
        ln = self._get_line()
        coords = [float(to_decimal(v, line=ln)) for v in (x1, y1, x2, y2)]
        return self._c.create_oval(*coords, fill=str(fill), outline=str(outline) or str(fill))

    def label(self, x, y, content="", fill="#ffffff", size=12):
        ln = self._get_line()
        px = float(to_decimal(x, line=ln))
        py = float(to_decimal(y, line=ln))
        sz = int(to_decimal(size, line=ln))
        return self._c.create_text(px, py, text=str(content), fill=str(fill), font=("Arial", sz, "bold"))

    def after(self, ms, callback):
        delay = max(1, int(to_decimal(ms, line=self._get_line())))

        def _wrapped():
            if callable(callback):
                if hasattr(self, "_runtime") and self._runtime is not None:
                    self._runtime._start_time = _pytime.perf_counter()
                try:
                    callback()
                except EascoError as err:
                    if hasattr(self, "_runtime") and self._runtime is not None:
                        if self._runtime._is_error_skipped(err):
                            return
                        self._runtime.output_callback(f"[!] {err}")
                    else:
                        raise

        return self._c.after(delay, _wrapped)


class _EascoGuiWindow:
    def __init__(self, tk_win, get_line_fn, control_lib=None):
        self._win = tk_win
        self._get_line = get_line_fn
        self._control = control_lib

    def text(self, content="", size=12):
        sz = int(to_decimal(size, line=self._get_line()))
        lbl = tk.Label(self._win, text=str(content), font=("Arial", sz))
        lbl.pack(pady=6)
        return lbl

    def button(self, label="OK", action=None):
        def _on_click():
            if callable(action):
                action()

        btn = tk.Button(self._win, text=str(label), command=_on_click)
        btn.pack(pady=6)
        return btn

    def canvas(self, width=360, height=520, bg="#222222"):
        ln = self._get_line()
        w = int(to_decimal(width, line=ln))
        h = int(to_decimal(height, line=ln))
        c = tk.Canvas(self._win, width=w, height=h, bg=str(bg), highlightthickness=0)
        c.pack(pady=4)
        return _EascoGuiCanvas(c, self._get_line)

    def on_key(self, key_name, action):
        k = str(key_name).strip()
        binding_map = {
            "left": "<Left>",
            "right": "<Right>",
            "up": "<Up>",
            "down": "<Down>",
            "space": "<space>",
        }
        seq = binding_map.get(k.lower(), k if k.startswith("<") else f"<Key-{k}>")
        def _handler(event=None):
            if callable(action):
                action()
        self._win.bind(seq, _handler)
        self._win.focus_set()

    def close(self):
        self._win.destroy()


class EascoOsLib:
    def __init__(self, get_line_fn):
        self._get_line = get_line_fn

    def cwd(self):
        return EascoText(_pyos.getcwd())

    def list(self, path="."):
        return EascoArray(EascoText(name) for name in _pyos.listdir(str(path)))

    def exists(self, path):
        return _pyos.path.exists(str(path))

    def mkdir(self, path):
        _pyos.makedirs(str(path), exist_ok=True)
        return True

    def name(self):
        return EascoText(platform.system())

    def env(self, key, default=""):
        return EascoText(_pyos.environ.get(str(key), str(default)))


class EascoSoundLib:
    def __init__(self, get_line_fn):
        self._get_line = get_line_fn

    def beep(self, freq=800, duration=300, times=1):
        ln = self._get_line()
        f = int(to_decimal(freq, line=ln))
        dur = int(to_decimal(duration, line=ln))
        count = max(1, int(to_decimal(times, line=ln)))
        f = max(37, min(32767, f))
        dur = max(1, dur)

        for idx in range(count):
            if _winsound is not None:
                _winsound.Beep(f, dur)
            else:
                sys.stdout.write("\a")
                sys.stdout.flush()
                _pytime.sleep(dur / 1000.0)
            if idx + 1 < count:
                _pytime.sleep(0.05)

    def play(self, file_path):
        ln = self._get_line()
        path = str(file_path)
        if not _pyos.path.exists(path):
            raise EascoError(f"Line {ln}: Sound file not found '{path}'", line=ln)
        if _winsound is not None and path.lower().endswith(".wav"):
            _winsound.PlaySound(path, _winsound.SND_FILENAME | _winsound.SND_ASYNC)
            return True
        if sys.platform.startswith("win"):
            _pyos.startfile(path)
        elif sys.platform == "darwin":
            subprocess.Popen(["afplay", path])
        else:
            subprocess.Popen(["xdg-open", path])
        return True

    def stop(self):
        if _winsound is not None:
            _winsound.PlaySound(None, _winsound.SND_PURGE)

    def note(self, note_name, duration=300):
        notes_hz = {
            "C4": 262, "D4": 294, "E4": 330, "F4": 349,
            "G4": 392, "A4": 440, "B4": 494,
            "C5": 523, "D5": 587, "E5": 659, "F5": 698,
            "G5": 784, "A5": 880, "B5": 988,
        }
        key = str(note_name).strip().upper()
        freq = notes_hz.get(key, 440)
        self.beep(freq=freq, duration=duration, times=1)


class EascoTimeLib:
    def __init__(self, check_tle_fn, get_line_fn):
        self._check_tle = check_tle_fn
        self._get_line = get_line_fn
        self._mark = _pytime.perf_counter()

    def now(self):
        return to_decimal(_pytime.perf_counter(), line=self._get_line())

    def clock(self):
        return to_decimal(_pytime.time(), line=self._get_line())

    def start(self):
        self._mark = _pytime.perf_counter()
        return Decimal(0)

    def elapsed(self):
        diff = _pytime.perf_counter() - self._mark
        return to_decimal(diff, line=self._get_line())

    def sleep(self, seconds):
        ln = self._get_line()
        sec = float(to_decimal(seconds, line=ln))
        if sec < 0:
            raise EascoError(f"Line {ln}: Sleep duration cannot be negative", line=ln)
        end_t = _pytime.perf_counter() + sec
        while True:
            self._check_tle(ln)
            rem = end_t - _pytime.perf_counter()
            if rem <= 0:
                break
            _pytime.sleep(min(0.02, rem))

    def wait(self, seconds):
        self.sleep(seconds)


def _normalize_key_seq(key_name):
    k = str(key_name).strip()
    binding_map = {
        "left": "<Left>",
        "right": "<Right>",
        "up": "<Up>",
        "down": "<Down>",
        "space": "<space>",
        "enter": "<Return>",
        "esc": "<Escape>",
        "escape": "<Escape>",
    }
    low = k.lower()
    if low in binding_map:
        return binding_map[low]
    if k.startswith("<") and k.endswith(">"):
        return k
    if len(k) == 1:
        return f"<Key-{k}>"
    return f"<{k[0].upper()}{k[1:]}>"


class EascoControlLib:
    """Thư viện điều khiển phím & tương tác (#control): ifpresskey(key, action), pressed(key), on_release(key, action)."""

    def __init__(self, get_line_fn):
        self._get_line = get_line_fn
        self._windows = []
        self._press_handlers = []
        self._release_handlers = []
        self._pressed_keys = set()

    def attach_window(self, tk_win):
        if tk_win is None:
            return
        if tk_win in self._windows:
            return
        self._windows.append(tk_win)
        tk_win.bind("<KeyPress>", self._on_key_press, add="+")
        tk_win.bind("<KeyRelease>", self._on_key_release, add="+")
        tk_win.focus_set()
        for seq, fn in self._press_handlers:
            tk_win.bind(seq, fn, add="+")
        for seq, fn in self._release_handlers:
            tk_win.bind(seq, fn, add="+")

    def _on_key_press(self, event=None):
        if event is None:
            return
        ks = (getattr(event, "keysym", "") or "").lower()
        ch = (getattr(event, "char", "") or "").lower()
        if ks:
            self._pressed_keys.add(ks)
        if ch:
            self._pressed_keys.add(ch)

    def _on_key_release(self, event=None):
        if event is None:
            return
        ks = (getattr(event, "keysym", "") or "").lower()
        ch = (getattr(event, "char", "") or "").lower()
        if ks:
            self._pressed_keys.discard(ks)
        if ch:
            self._pressed_keys.discard(ch)

    def ifpresskey(self, key_name, action):
        seq = _normalize_key_seq(key_name)

        def _handler(event=None):
            self._on_key_press(event)
            if callable(action):
                action()

        self._press_handlers.append((seq, _handler))
        for win in list(self._windows):
            try:
                win.bind(seq, _handler, add="+")
                win.focus_set()
            except Exception:
                pass
        return True

    def on_release(self, key_name, action):
        seq = _normalize_key_seq(key_name)

        def _handler(event=None):
            self._on_key_release(event)
            if callable(action):
                action()

        self._release_handlers.append((seq, _handler))
        for win in list(self._windows):
            try:
                win.bind(seq, _handler, add="+")
            except Exception:
                pass
        return True

    def pressed(self, key_name):
        k = str(key_name).strip().lower()
        aliases = {
            "left": "left",
            "right": "right",
            "up": "up",
            "down": "down",
            "space": "space",
            "enter": "return",
            "esc": "escape",
            "escape": "escape",
        }
        target = aliases.get(k, k)
        return target in self._pressed_keys


class EascoRuntime:
    SUPPORTED_LIBS = {"math", "GUI", "os", "sound", "time", "control"}

    def __init__(
        self,
        output_callback=None,
        input_callback=None,
        lang="en",
        precision=DEFAULT_PREC,
        time_limit=DEFAULT_TIME_LIMIT_SEC,
        base_dir=None,
    ):
        self.output_callback = output_callback or print
        self.input_callback = input_callback or (lambda prompt="": input(prompt))
        self.lang = lang if lang in LANG_TEXT else "en"
        self.precision = int(precision) if precision and int(precision) > 0 else DEFAULT_PREC
        self.time_limit = (
            float(time_limit) if time_limit and float(time_limit) > 0 else DEFAULT_TIME_LIMIT_SEC
        )
        self.base_dir = base_dir
        self.current_line = 1
        self._start_time = 0.0
        self._tick_counter = 0
        self.imported_libs = set()
        self.skipped_errors = set()
        self._vars = {}
        self._fn_shared_vars = []
        getcontext().prec = self.precision
        self.env = {}
        self._expr_cache = {}

    def t(self, key, **kwargs):
        template = LANG_TEXT[self.lang][key]
        return template.format(**kwargs) if kwargs else template

    def log(self, val):
        self.output_callback(format_easco_output(val))

    def set_precision(self, prec, line=None):
        ln = line if line is not None else self.current_line
        try:
            p = int(to_decimal(prec, line=ln))
            if p < 1:
                raise EascoError(self.t("invalid_prec", line=ln, val=prec), line=ln)
        except EascoError:
            raise
        except Exception:
            raise EascoError(self.t("invalid_prec", line=ln, val=prec), line=ln)
        self.precision = p
        getcontext().prec = p
        return p

    def _check_tle(self, line=None):
        ln = line if line is not None else self.current_line
        self._tick_counter += 1
        if (self._tick_counter & 1023) == 0:
            elapsed = _pytime.perf_counter() - self._start_time
            if elapsed > self.time_limit:
                if "TLE" in self.skipped_errors or "ALL" in self.skipped_errors or "*" in self.skipped_errors:
                    self._start_time = _pytime.perf_counter()
                    return
                sec_lbl = (
                    int(self.time_limit) if self.time_limit.is_integer() else self.time_limit
                )
                raise TimeLimitExceededError(
                    self.t("tle", line=ln, sec=sec_lbl),
                    line=ln,
                )

    def _auto_cast_input(self, raw_val):
        if raw_val is None:
            return ""
        s = str(raw_val)
        st = s.strip()
        if re.fullmatch(r"[+-]?\d+", st):
            return Decimal(st)
        if re.fullmatch(r"[+-]?(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?", st):
            try:
                return Decimal(st)
            except InvalidOperation:
                return s
        return EascoText(s)

    def _rewrite_round_calls(self, expr_str, line_expr):
        pattern = re.compile(
            r"\bround\s*:\s*([+-]?(?:\d+(?:\.\d+)?|\.\d+|[A-Za-z_][A-Za-z0-9_]*))\s*\("
        )
        pos = 0
        while True:
            match = pattern.search(expr_str, pos)
            if not match:
                break
            in_q = None
            esc = False
            for k in range(match.start()):
                c = expr_str[k]
                if in_q:
                    if esc:
                        esc = False
                    elif c == "\\":
                        esc = True
                    elif c == in_q:
                        in_q = None
                elif c in ('"', "'"):
                    in_q = c
            if in_q:
                pos = match.end()
                continue

            step_token = match.group(1)
            open_paren_idx = match.end() - 1
            depth = 0
            close_paren_idx = -1
            in_str = None
            escape = False
            for idx in range(open_paren_idx, len(expr_str)):
                ch = expr_str[idx]
                if in_str:
                    if escape:
                        escape = False
                    elif ch == "\\":
                        escape = True
                    elif ch == in_str:
                        in_str = None
                    continue
                if ch in ('"', "'"):
                    in_str = ch
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        close_paren_idx = idx
                        break
            if close_paren_idx == -1:
                break
            inner_arg = expr_str[open_paren_idx + 1 : close_paren_idx].strip()
            replacement = f"_easco_round_colon({step_token}, {line_expr}, {inner_arg})"
            expr_str = expr_str[: match.start()] + replacement + expr_str[close_paren_idx + 1 :]
            pos = match.start() + len(replacement)
        return expr_str

    def _wrap_array_literals(self, code_seg):
        out = []
        i = 0
        n = len(code_seg)
        while i < n:
            ch = code_seg[i]
            if ch in ('"', "'"):
                quote = ch
                out.append(ch)
                i += 1
                while i < n:
                    c = code_seg[i]
                    out.append(c)
                    if c == "\\" and i + 1 < n:
                        i += 1
                        out.append(code_seg[i])
                    elif c == quote:
                        break
                    i += 1
                i += 1
                continue

            if ch == "[":
                j = len(out) - 1
                while j >= 0 and out[j].isspace():
                    j -= 1
                prev_ch = out[j] if j >= 0 else ""
                is_indexing = bool(prev_ch) and (prev_ch.isalnum() or prev_ch in ("_", ")", "]"))
                if not is_indexing:
                    depth = 0
                    end_idx = -1
                    in_q = None
                    k = i
                    while k < n:
                        ck = code_seg[k]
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
                                end_idx = k
                                break
                        k += 1
                    if end_idx != -1:
                        inner = self._wrap_array_literals(code_seg[i + 1 : end_idx])
                        out.append(f"_ARR([{inner}])")
                        i = end_idx + 1
                        continue
            out.append(ch)
            i += 1
        return "".join(out)

    def _translate_expr(self, expr, line_expr="_easco_line"):
        raw_expr = self._rewrite_round_calls(expr.strip(), line_expr)
        parts = re.split(r'("(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\')', raw_expr)
        for idx in range(1, len(parts), 2):
            parts[idx] = f"_TXT({parts[idx]})"
        for idx in range(0, len(parts), 2):
            seg = parts[idx]
            seg = re.sub(r"\.del\s*\(", ".del_(", seg)
            seg = self._wrap_array_literals(seg)
            seg = seg.replace("^", "**")
            seg = re.sub(
                r'(?<![A-Za-z0-9_"\'\.])(\d+\.\d+|\.\d+|\d+)(?![A-Za-z0-9_"\'\.])',
                r'_D("\1")',
                seg,
            )
            parts[idx] = seg
        return "".join(parts)

    def _scan_imports(self, lines):
        imported = set()
        for raw in lines:
            st = raw.strip()
            if st.startswith("#"):
                m = re.fullmatch(r"#\s*([A-Za-z_][A-Za-z0-9_]*)", st)
                if m and m.group(1) in self.SUPPORTED_LIBS:
                    imported.add(m.group(1))
        return imported

    def _scan_skips(self, lines):
        skipped = set()
        for raw in lines:
            st = raw.strip()
            m = re.fullmatch(r"skip\s*\(\s*([A-Za-z_][A-Za-z0-9_]*|\*|'[^']+'|\"[^\"]+\")\s*\)", st)
            if m:
                token = m.group(1).strip("'\"")
                skipped.add(token.upper() if token.lower() in ("tle", "all") else token)
        return skipped

    def parse_lines(self, lines, start_line=1):
        parsed = []
        i = 0
        while i < len(lines):
            line_no = start_line + i
            raw = lines[i].replace("\t", "    ")
            stripped = raw.strip()

            if not stripped or stripped.startswith("//") or stripped.startswith("#"):
                i += 1
                continue

            indent = len(raw) - len(raw.lstrip(" "))

            block = []
            block_start = line_no + 1
            if stripped.endswith(":"):
                j = i + 1
                while j < len(lines):
                    sub_raw = lines[j].replace("\t", "    ")
                    sub_strip = sub_raw.strip()
                    if not sub_strip or sub_strip.startswith("//") or sub_strip.startswith("#"):
                        j += 1
                        continue
                    sub_indent = len(sub_raw) - len(sub_raw.lstrip(" "))
                    if sub_indent > indent:
                        block.append(
                            sub_raw[indent + 4 :]
                            if len(sub_raw) >= indent + 4
                            else sub_raw.lstrip(" ")
                        )
                        j += 1
                    else:
                        break
                parsed.append((line_no, stripped, self.parse_lines(block, start_line=block_start)))
                i = j
            else:
                parsed.append((line_no, stripped, None))
                i += 1
        return parsed

    def _build_base_env(self, imported_libs):
        line_box = [1]

        def get_line():
            return line_box[0]

        def set_line(ln):
            line_box[0] = ln
            self.current_line = ln
            self._check_tle(ln)

        def easco_input(prompt=""):
            text_prompt = str(prompt) if prompt is not None else ""
            raw = self.input_callback(text_prompt)
            return self._auto_cast_input(raw)

        def easco_int(x):
            return Decimal(int(to_decimal(x, line=get_line())))

        def easco_float(x):
            if isinstance(x, float):
                return x
            return float(to_decimal(x, line=get_line()))

        def easco_decimal(x):
            return to_decimal(x, line=get_line())

        def easco_range(*args):
            converted = [int(to_decimal(a, line=get_line())) for a in args]
            return EascoArray(Decimal(n) for n in range(*converted))

        def easco_round_colon(step, ln, val, mode=None):
            return easco_round(val, step=step, mode=mode, line=ln or get_line())

        def easco_round_fn(val, step=1, mode=None):
            return easco_round(val, step=step, mode=mode, line=get_line())

        def easco_set_prec(prec, ln=None):
            return self.set_precision(prec, line=ln or get_line())

        def easco_bool_cond(cond_val):
            self._check_tle(get_line())
            return bool(cond_val)

        env = {
            "input": easco_input,
            "str": lambda x: format_easco_output(x),
            "int": easco_int,
            "float": easco_float,
            "decimal": easco_decimal,
            "list": list,
            "len": lambda x: Decimal(len(x)),
            "abs": abs,
            "min": lambda *a: easco_min(*a, line=get_line()),
            "max": lambda *a: easco_max(*a, line=get_line()),
            "avg": lambda *a: easco_avg(*a, line=get_line()),
            "arrange": lambda arr, reverse=False: easco_arrange(arr, reverse=reverse, line=get_line()),
            "range": easco_range,
            "round": easco_round_fn,
            "set_prec": easco_set_prec,
            "_ARR": EascoArray,
            "_TXT": EascoText,
            "_D": Decimal,
            "_easco_round_colon": easco_round_colon,
            "_easco_print": self.log,
            "_set_prec": easco_set_prec,
            "_tick": lambda ln: self._check_tle(ln),
            "_cond": easco_bool_cond,
            "_E_VARS": self._vars,
            "_set_line": set_line,
            "_get_line": get_line,
        }

        ctrl_obj = EascoControlLib(get_line) if "control" in imported_libs else None
        if ctrl_obj is not None:
            env["control"] = ctrl_obj
        if "math" in imported_libs:
            env["math"] = EascoMathLib(get_line)
        if "GUI" in imported_libs:
            gui_inst = EascoGuiLib(get_line, control_lib=ctrl_obj)
            _orig_canvas = gui_inst.canvas

            def _canvas_with_rt(*args, **kwargs):
                w_canv = _orig_canvas(*args, **kwargs)
                w_canv._runtime = self
                return w_canv

            gui_inst.canvas = _canvas_with_rt
            env["GUI"] = gui_inst
        if "os" in imported_libs:
            env["os"] = EascoOsLib(get_line)
        if "sound" in imported_libs:
            env["sound"] = EascoSoundLib(get_line)
        if "time" in imported_libs:
            env["time"] = EascoTimeLib(self._check_tle, get_line)

        return env

    def _collect_all_define_assigned_vars(self, nodes):
        names = []
        if not nodes:
            return names
        for _, stmt, sub_tree in nodes:
            m_def = re.fullmatch(
                r"define\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*:",
                stmt,
            )
            if m_def and sub_tree:
                raw_params = m_def.group(2).strip()
                params_list = [p.strip() for p in raw_params.split(",") if p.strip()] if raw_params else []
                for v in self._collect_assigned_vars(sub_tree):
                    if v not in params_list and v not in names:
                        names.append(v)
            if sub_tree:
                for sub_v in self._collect_all_define_assigned_vars(sub_tree):
                    if sub_v not in names:
                        names.append(sub_v)
        return names

    def _collect_assigned_vars(self, nodes):
        names = []
        if not nodes:
            return names
        for _, stmt, sub_tree in nodes:
            m_assign = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)", stmt)
            if m_assign:
                v = m_assign.group(1)
                if v not in names:
                    names.append(v)
            if sub_tree:
                for sub_v in self._collect_assigned_vars(sub_tree):
                    if sub_v not in names:
                        names.append(sub_v)
        return names

    def _emit_py_lines(self, nodes, level=1, loop_counter=0):
        indent = "    " * level
        out = []
        if not nodes:
            out.append(f"{indent}pass")
            return out, loop_counter

        for line_no, stmt, sub_tree in nodes:
            for _sv in getattr(self, "_fn_shared_vars", []):
                out.append(f"{indent}if '{_sv}' in _E_VARS:")
                out.append(f"{indent}    {_sv} = _E_VARS['{_sv}']")
            m_def = re.fullmatch(
                r"define\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*:",
                stmt,
            )
            if m_def:
                fn_name = m_def.group(1)
                raw_params = m_def.group(2).strip()
                params_list = [p.strip() for p in raw_params.split(",") if p.strip()] if raw_params else []
                for p in params_list:
                    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", p):
                        raise EascoError(
                            self.t("syntax_fail", line=line_no, stmt=stmt),
                            line=line_no,
                        )
                out.append(f"{indent}def {fn_name}({', '.join(params_list)}):")
                out.append(f"{indent}    _set_line({line_no})")
                init_vars = []
                for v in self._collect_assigned_vars(sub_tree) + getattr(self, "_fn_shared_vars", []):
                    if v not in params_list and v not in init_vars:
                        init_vars.append(v)
                for v in init_vars:
                    out.append(f"{indent}    {v} = _E_VARS.get('{v}', _D('0'))")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
                for v in init_vars:
                    out.append(f"{indent}    _E_VARS['{v}'] = {v}")
                continue

            if stmt == "return":
                out.append(f"{indent}return")
                continue

            if stmt.startswith("return "):
                ret_expr = self._translate_expr(stmt[7:], str(line_no))
                out.append(f"{indent}return {ret_expr}")
                continue

            if stmt.startswith("else if ") and stmt.endswith(":"):
                cond_expr = self._translate_expr(stmt[8:-1], str(line_no))
                out.append(f"{indent}elif _cond({cond_expr}):")
                out.append(f"{indent}    _set_line({line_no})")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
                continue

            if stmt == "else:":
                out.append(f"{indent}else:")
                out.append(f"{indent}    _set_line({line_no})")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
                continue

            out.append(f"{indent}_set_line({line_no})")

            if stmt == "forever:":
                out.append(f"{indent}while True:")
                out.append(f"{indent}    _tick({line_no})")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
            elif re.fullmatch(r"skip\s*\(.+\)", stmt):
                out.append(f"{indent}pass")
            elif stmt == "break":
                out.append(f"{indent}break")
            elif stmt.startswith("for ") and " in " in stmt and stmt.endswith(":"):
                inner = stmt[4:-1].strip()
                var_part, iter_part = inner.split(" in ", 1)
                var_name = var_part.strip()
                iter_expr = self._translate_expr(iter_part.strip(), str(line_no))
                if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", var_name):
                    raise EascoError(
                        self.t("syntax_fail", line=line_no, stmt=stmt),
                        line=line_no,
                    )
                out.append(f"{indent}for {var_name} in {iter_expr}:")
                out.append(f"{indent}    _tick({line_no})")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
            elif stmt.startswith("repeat ") and stmt.endswith(":"):
                count_expr = self._translate_expr(stmt[7:-1], str(line_no))
                loop_var = f"_rep_{loop_counter}"
                loop_counter += 1
                out.append(f"{indent}for {loop_var} in range(max(0, int(float({count_expr})))):")
                out.append(f"{indent}    _tick({line_no})")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
            elif stmt.startswith("while ") and stmt.endswith(":"):
                cond_expr = self._translate_expr(stmt[6:-1], str(line_no))
                out.append(f"{indent}while _cond({cond_expr}):")
                out.append(f"{indent}    _tick({line_no})")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
            elif stmt.startswith("if ") and stmt.endswith(":"):
                cond_expr = self._translate_expr(stmt[3:-1], str(line_no))
                out.append(f"{indent}if _cond({cond_expr}):")
                out.append(f"{indent}    _set_line({line_no})")
                body, loop_counter = self._emit_py_lines(sub_tree, level + 1, loop_counter)
                out.extend(body)
            elif stmt.startswith("print "):
                val_expr = self._translate_expr(stmt[6:], str(line_no))
                out.append(f"{indent}_easco_print({val_expr})")
            else:
                m_idx_assign = re.fullmatch(
                    r"([A-Za-z_][A-Za-z0-9_]*)\s*\[(.+?)\]\s*=\s*(.+)", stmt
                )
                m_assign = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)", stmt)
                if m_idx_assign:
                    arr_name = m_idx_assign.group(1)
                    idx_expr = self._translate_expr(m_idx_assign.group(2), str(line_no))
                    rhs_expr = self._translate_expr(m_idx_assign.group(3), str(line_no))
                    full_stmt = f"{arr_name}[{idx_expr}] = {rhs_expr}"
                    try:
                        compile(full_stmt, "<easco-idx-assign>", "exec")
                    except Exception as e:
                        raise EascoError(
                            self.t("expr_fail", line=line_no, expr=stmt, msg=e),
                            line=line_no,
                        )
                    out.append(f"{indent}{full_stmt}")
                elif m_assign:
                    var_name = m_assign.group(1)
                    raw_rhs = m_assign.group(2).strip()
                    rhs_expr = self._translate_expr(raw_rhs, str(line_no))
                    try:
                        compile(rhs_expr, "<easco-rhs>", "eval")
                    except Exception as e:
                        raise EascoError(
                            self.t("expr_fail", line=line_no, expr=raw_rhs, msg=e),
                            line=line_no,
                        )
                    if raw_rhs == var_name:
                        out.append(f"{indent}if '{var_name}' in _E_VARS:")
                        out.append(f"{indent}    {var_name} = _E_VARS['{var_name}']")
                    else:
                        out.append(f"{indent}{var_name} = {rhs_expr}")
                        out.append(f"{indent}_E_VARS['{var_name}'] = {var_name}")
                        if var_name == "prec":
                            out.append(f"{indent}_set_prec({var_name}, {line_no})")
                else:
                    if stmt.endswith(":"):
                        raise EascoError(
                            self.t("syntax_fail", line=line_no, stmt=stmt),
                            line=line_no,
                        )
                    py_expr = self._translate_expr(stmt, str(line_no))
                    try:
                        compile(py_expr, "<easco-check>", "eval")
                    except Exception as e:
                        raise EascoError(
                            self.t("expr_fail", line=line_no, expr=stmt, msg=e),
                            line=line_no,
                        )
                    out.append(f"{indent}{py_expr}")

        return out, loop_counter

    def _load_local_ec_libs(self, imported_libs, base_dir=None):
        search_dir = base_dir or _pyos.getcwd()
        extra_env = {}
        for lib_name in imported_libs:
            if lib_name in self.SUPPORTED_LIBS:
                continue
            ec_path = _pyos.path.join(search_dir, f"{lib_name}.ec")
            if _pyos.path.isfile(ec_path):
                with open(ec_path, "r", encoding="utf-8") as f:
                    lib_src = f.read()
                sub_rt = EascoRuntime(
                    output_callback=self.output_callback,
                    input_callback=self.input_callback,
                    lang=self.lang,
                    precision=self.precision,
                    time_limit=self.time_limit,
                )
                sub_ns = sub_rt.eval_module_ns(lib_src, base_dir=search_dir)
                class _UserEcModule:
                    pass
                mod_obj = _UserEcModule()
                for k, v in sub_ns.items():
                    if not k.startswith("_") and k not in (
                        "input", "str", "int", "float", "decimal", "len", "abs",
                        "min", "max", "avg", "arrange", "range", "round", "set_prec",
                    ):
                        setattr(mod_obj, k, v)
                extra_env[lib_name] = mod_obj
        return extra_env

    def _scan_all_libs(self, lines):
        found = set()
        for raw in lines:
            st = raw.strip()
            if st.startswith("#"):
                m = re.fullmatch(r"#\s*([A-Za-z_][A-Za-z0-9_]*)", st)
                if m:
                    found.add(m.group(1))
        return found

    def eval_module_ns(self, source_code, base_dir=None):
        getcontext().prec = self.precision
        lines = source_code.splitlines()
        libs = self._scan_all_libs(lines)
        self.skipped_errors = self._scan_skips(lines)
        tree = self.parse_lines(lines)
        body_lines, _ = self._emit_py_lines(tree, level=0)
        py_source = "\n".join(body_lines) + "\n"
        code_obj = compile(py_source, "<easco-mod>", "exec")
        ns = {"__builtins__": {}}
        ns.update(self._build_base_env(libs))
        ns.update(self._load_local_ec_libs(libs, base_dir=base_dir))
        self._tick_counter = 0
        self._start_time = _pytime.perf_counter()
        exec(code_obj, ns)
        return ns

    def compile_code(self, source_code, base_dir=None):
        getcontext().prec = self.precision
        self._tick_counter = 0
        self.current_line = 1
        lines = source_code.splitlines()
        self.imported_libs = self._scan_all_libs(lines)
        self.skipped_errors = self._scan_skips(lines)
        tree = self.parse_lines(lines)
        self._fn_shared_vars = self._collect_all_define_assigned_vars(tree)
        body_lines, _ = self._emit_py_lines(tree, level=1)
        py_source = "def _easco_main():\n" + "\n".join(body_lines) + "\n"

        try:
            code_obj = compile(py_source, "<easco-exec>", "exec")
        except EascoError:
            raise
        except SyntaxError as e:
            ln = e.lineno or self.current_line
            raise EascoError(
                self.t("expr_fail", line=ln, expr=stmt_preview(source_code), msg=e.msg),
                line=ln,
            )
        except Exception as e:
            raise EascoError(
                self.t("expr_fail", line=self.current_line, expr=stmt_preview(source_code), msg=e),
                line=self.current_line,
            )

        ns = {"__builtins__": {}}
        ns.update(self._build_base_env(self.imported_libs))
        ns.update(self._load_local_ec_libs(self.imported_libs, base_dir=self.base_dir))
        exec(code_obj, ns)
        return ns["_easco_main"], ns["_get_line"]

    def _format_exception(self, exc, get_line_fn):
        if isinstance(exc, EascoError):
            return str(exc)
        ln = get_line_fn() if callable(get_line_fn) else self.current_line
        if isinstance(exc, NameError):
            m = re.search(r"name '([A-Za-z_][A-Za-z0-9_]*)' is not defined", str(exc))
            if m and m.group(1) in self.SUPPORTED_LIBS and m.group(1) not in self.imported_libs:
                return self.t("lib_not_imported", line=ln, lib=m.group(1))
            return self.t("undefined", line=ln, msg=exc)
        if isinstance(exc, ZeroDivisionError):
            return self.t("div_zero", line=ln)
        if isinstance(exc, IndexError):
            return self.t("index_err", line=ln, msg=exc)
        if isinstance(exc, TypeError):
            return self.t("type_err", line=ln, msg=exc)
        if isinstance(exc, (ValueError, InvalidOperation)):
            return self.t("value_err", line=ln, msg=exc)
        if isinstance(exc, (OverflowError, ArithmeticError)):
            return self.t("math_err", line=ln, msg=exc)
        return self.t("runtime_err", line=ln, kind=type(exc).__name__, msg=exc)

    def _is_error_skipped(self, exc):
        if not self.skipped_errors:
            return False
        if "ALL" in self.skipped_errors or "*" in self.skipped_errors:
            return True
        if isinstance(exc, TimeLimitExceededError) and "TLE" in self.skipped_errors:
            return True
        exc_name = type(exc).__name__
        if exc_name in self.skipped_errors:
            return True
        for s in self.skipped_errors:
            if s.lower() in str(exc).lower():
                return True
        return False

    def _emit_py_lines_skippable(self, nodes, level=1, loop_counter=0):
        indent = "    " * level
        out = []
        if not nodes:
            out.append(f"{indent}pass")
            return out, loop_counter

        for line_no, stmt, sub_tree in nodes:
            m_def = re.fullmatch(
                r"define\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*:",
                stmt,
            )
            if m_def:
                fn_name = m_def.group(1)
                raw_params = m_def.group(2).strip()
                params_list = [p.strip() for p in raw_params.split(",") if p.strip()] if raw_params else []
                for p in params_list:
                    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", p):
                        raise EascoError(
                            self.t("syntax_fail", line=line_no, stmt=stmt),
                            line=line_no,
                        )
                out.append(f"{indent}def {fn_name}({', '.join(params_list)}):")
                out.append(f"{indent}    _set_line({line_no})")
                init_vars = []
                for v in self._collect_assigned_vars(sub_tree) + getattr(self, "_fn_shared_vars", []):
                    if v not in params_list and v not in init_vars:
                        init_vars.append(v)
                for v in init_vars:
                    out.append(f"{indent}    {v} = _E_VARS['{v}'] if '{v}' in _E_VARS else _D('0')")
                body, loop_counter = self._emit_py_lines_skippable(sub_tree, level + 1, loop_counter)
                out.extend(body)
                for v in init_vars:
                    out.append(f"{indent}    _E_VARS['{v}'] = {v}")
                continue

            if stmt == "return":
                out.append(f"{indent}return")
                continue

            if stmt.startswith("return "):
                ret_expr = self._translate_expr(stmt[7:], str(line_no))
                out.append(f"{indent}return {ret_expr}")
                continue

            if stmt.startswith("else if ") and stmt.endswith(":"):
                cond_expr = self._translate_expr(stmt[8:-1], str(line_no))
                out.append(f"{indent}elif _cond({cond_expr}):")
                out.append(f"{indent}    _set_line({line_no})")
                body, loop_counter = self._emit_py_lines_skippable(sub_tree, level + 1, loop_counter)
                out.extend(body)
                continue

            if stmt == "else:":
                out.append(f"{indent}else:")
                out.append(f"{indent}    _set_line({line_no})")
                body, loop_counter = self._emit_py_lines_skippable(sub_tree, level + 1, loop_counter)
                out.extend(body)
                continue

            if re.fullmatch(r"skip\s*\(.+\)", stmt):
                out.append(f"{indent}pass")
                continue

            if stmt == "break":
                out.append(f"{indent}break")
                continue

            if stmt == "forever:":
                out.append(f"{indent}_set_line({line_no})")
                out.append(f"{indent}while True:")
                out.append(f"{indent}    _tick({line_no})")
                body, loop_counter = self._emit_py_lines_skippable(sub_tree, level + 1, loop_counter)
                out.extend(body)
                continue

            if stmt.startswith("while ") and stmt.endswith(":"):
                cond_expr = self._translate_expr(stmt[6:-1], str(line_no))
                out.append(f"{indent}_set_line({line_no})")
                out.append(f"{indent}while _cond({cond_expr}):")
                out.append(f"{indent}    _tick({line_no})")
                body, loop_counter = self._emit_py_lines_skippable(sub_tree, level + 1, loop_counter)
                out.extend(body)
                continue

            if stmt.startswith("repeat ") and stmt.endswith(":"):
                count_expr = self._translate_expr(stmt[7:-1], str(line_no))
                loop_var = f"_rep_{loop_counter}"
                loop_counter += 1
                out.append(f"{indent}_set_line({line_no})")
                out.append(f"{indent}for {loop_var} in range(max(0, int(float({count_expr})))):")
                out.append(f"{indent}    _tick({line_no})")
                body, loop_counter = self._emit_py_lines_skippable(sub_tree, level + 1, loop_counter)
                out.extend(body)
                continue

            single_lines, loop_counter = self._emit_py_lines([(line_no, stmt, sub_tree)], level=level, loop_counter=loop_counter)
            out.extend(single_lines)

        return out, loop_counter

    def run_code(self, source_code):
        get_line_fn = lambda: self.current_line
        try:
            getcontext().prec = self.precision
            self._tick_counter = 0
            self.current_line = 1
            lines = source_code.splitlines()
            self.imported_libs = self._scan_all_libs(lines)
            self.skipped_errors = self._scan_skips(lines)
            tree = self.parse_lines(lines)
            self._fn_shared_vars = self._collect_all_define_assigned_vars(tree)

            body_lines, _ = self._emit_py_lines_skippable(tree, level=1)

            py_source = "def _easco_main():\n" + "\n".join(body_lines) + "\n"
            code_obj = compile(py_source, "<easco-exec>", "exec")
            ns = {"__builtins__": {}}
            ns.update(self._build_base_env(self.imported_libs))
            ns.update(self._load_local_ec_libs(self.imported_libs, base_dir=self.base_dir))
            ns["_TLE_EXC"] = TimeLimitExceededError
            ns["_reset_timer"] = lambda: setattr(self, "_start_time", _pytime.perf_counter())
            get_line_fn = ns["_get_line"]
            exec(code_obj, ns)

            self._tick_counter = 0
            self._start_time = _pytime.perf_counter()
            ns["_easco_main"]()
            ns.update(self._vars)
        except Exception as err:
            if self._is_error_skipped(err):
                return
            raise EascoError(self._format_exception(err, get_line_fn), line=get_line_fn())


def stmt_preview(src):
    for line in src.splitlines():
        s = line.strip()
        if s and not s.startswith("//") and not s.startswith("#"):
            return s
    return ""


DEFAULT_CODE = """#math
#time

// Khai báo #math ở trên mới dùng được thư viện math
print math.squareroot(16)
print math.root[3](27)

// Đo thời gian chạy bằng #time
time.start()
a = [1, 2, 5, 45, 65, 3]
print arrange(a)
print avg(a)
print time.elapsed()
"""

THEMES = {
    "dark": {
        "bg": "#1e1e1e",
        "fg": "#e6e6e6",
        "gutter_bg": "#252526",
        "gutter_fg": "#858585",
        "insert": "#ffffff",
        "bar_bg": "#2b2b2b",
        "btn_bg": "#383838",
        "console_bg": "#111111",
        "console_fg": "#eeeeee",
        "error_fg": "#ff6b6b",
        "string": "#4ec969",
        "number": "#ff9d3b",
        "comment": "#9a9a9a",
        "directive": "#c586c0",
        "keyword": "#569cd6",
        "skip_kw": "#ff9f43",
        "builtin": "#dcdcaa",
        "variable": "#9cdcfe",
        "err_tok": "#ff1e1e",
        "err_bg": "#4a1212",
    },
    "light": {
        "bg": "#ffffff",
        "fg": "#1f2328",
        "gutter_bg": "#f6f8fa",
        "gutter_fg": "#6e7781",
        "insert": "#000000",
        "bar_bg": "#f0f0f0",
        "btn_bg": "#e4e4e4",
        "console_bg": "#f6f8fa",
        "console_fg": "#1f2328",
        "error_fg": "#cf222e",
        "string": "#1a7f37",
        "number": "#e06c00",
        "comment": "#8c959f",
        "directive": "#8250df",
        "keyword": "#0550ae",
        "skip_kw": "#d97706",
        "builtin": "#953800",
        "variable": "#005cc5",
        "err_tok": "#ff0000",
        "err_bg": "#ffe4e4",
    },
}


class EditorTab:
    def __init__(self, parent, ide, title="untitled", content=""):
        self.ide = ide
        self.file_path = None
        self.title = title
        self._highlight_job = None

        self.frame = tk.Frame(parent)

        self.gutter = tk.Text(
            self.frame,
            width=5,
            padx=6,
            pady=4,
            font=("Consolas", 11),
            takefocus=0,
            borderwidth=0,
            highlightthickness=0,
            state=tk.DISABLED,
            cursor="arrow",
        )
        self.gutter.pack(side=tk.LEFT, fill=tk.Y)

        self.editor = tk.Text(
            self.frame,
            height=18,
            font=("Consolas", 11),
            undo=True,
            pady=4,
            borderwidth=0,
            highlightthickness=0,
        )
        self.vsb = tk.Scrollbar(self.frame, orient=tk.VERTICAL)
        self.editor.configure(yscrollcommand=self._on_text_scroll)
        self.vsb.configure(command=self._on_scrollbar)

        self.vsb.pack(side=tk.RIGHT, fill=tk.Y)
        self.editor.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        if content:
            self.editor.insert("1.0", content)
        self.editor.edit_modified(False)

        self.editor.bind("<F5>", lambda e: (self.ide.run_script(), "break")[1])
        self.editor.bind("<Control-s>", lambda e: (self.ide.save_file(), "break")[1])
        self.editor.bind("<Return>", self._on_return_key)
        self.editor.bind("<Tab>", self._on_tab_key)
        self.editor.bind("<<Modified>>", self._on_modified)
        self.editor.bind("<KeyRelease>", self._on_cursor_or_text_change)
        self.editor.bind("<ButtonRelease-1>", self._on_cursor_or_text_change)
        self.editor.bind("<MouseWheel>", self._on_wheel)
        self.editor.bind("<Configure>", lambda e: self.redraw_gutter())

        self.redraw_gutter()
        self.update_status()

    def _on_tab_key(self, event=None):
        self.editor.insert(tk.INSERT, "    ")
        return "break"

    def _on_return_key(self, event=None):
        idx = self.editor.index(tk.INSERT)
        line_no = int(idx.split(".")[0])
        line_text = self.editor.get(f"{line_no}.0", idx)
        full_line = self.editor.get(f"{line_no}.0", f"{line_no}.end")

        leading_spaces = len(full_line) - len(full_line.lstrip(" "))
        base_indent = " " * leading_spaces

        code_part = line_text.split("//", 1)[0].rstrip()
        if code_part.endswith(":"):
            new_indent = base_indent + "    "
        else:
            new_indent = base_indent

        self.editor.insert(tk.INSERT, "\n" + new_indent)
        self.editor.see(tk.INSERT)
        self.redraw_gutter()
        self.update_status()
        return "break"

    def _on_text_scroll(self, first, last):
        self.vsb.set(first, last)
        self.gutter.yview_moveto(first)

    def _on_scrollbar(self, *args):
        self.editor.yview(*args)
        self.gutter.yview(*args)

    def _on_wheel(self, event):
        delta = int(-1 * (event.delta / 120)) if event.delta else 0
        if delta:
            self.editor.yview_scroll(delta, "units")
            self.gutter.yview_scroll(delta, "units")
            self.redraw_gutter()
            return "break"
        return None

    def _on_cursor_or_text_change(self, event=None):
        self.redraw_gutter()
        self.update_status()

    def update_status(self):
        idx = self.editor.index(tk.INSERT)
        line_str, col_str = idx.split(".")
        self.ide.set_cursor_position(int(line_str), int(col_str) + 1)

    def redraw_gutter(self):
        line_count = int(self.editor.index("end-1c").split(".")[0])
        width_chars = max(3, len(str(line_count)) + 1)
        self.gutter.configure(width=width_chars)
        nums = "\n".join(str(i) for i in range(1, line_count + 1))
        self.gutter.configure(state=tk.NORMAL)
        self.gutter.delete("1.0", tk.END)
        self.gutter.insert("1.0", nums)
        self.gutter.configure(state=tk.DISABLED)
        first, _ = self.editor.yview()
        self.gutter.yview_moveto(first)

    def _on_modified(self, event=None):
        if self.editor.edit_modified():
            self.editor.edit_modified(False)
            self.redraw_gutter()
            self.update_status()
            if self._highlight_job is not None:
                self.ide.root.after_cancel(self._highlight_job)
            self._highlight_job = self.ide.root.after(40, self.highlight_syntax)

    def apply_theme(self, theme_dict):
        self.frame.configure(bg=theme_dict["bg"])
        self.gutter.configure(
            bg=theme_dict["gutter_bg"],
            fg=theme_dict["gutter_fg"],
        )
        self.editor.configure(
            bg=theme_dict["bg"],
            fg=theme_dict["fg"],
            insertbackground=theme_dict["insert"],
        )
        self.editor.tag_configure("string", foreground=theme_dict["string"])
        self.editor.tag_configure("number", foreground=theme_dict["number"])
        self.editor.tag_configure("comment", foreground=theme_dict["comment"])
        self.editor.tag_configure("directive", foreground=theme_dict["directive"])
        self.editor.tag_configure("keyword", foreground=theme_dict["keyword"])
        self.editor.tag_configure("skip_kw", foreground=theme_dict["skip_kw"], font=("Consolas", 11))
        self.editor.tag_configure("builtin", foreground=theme_dict["builtin"])
        self.editor.tag_configure("variable", foreground=theme_dict["variable"])
        self.editor.tag_configure(
            "err_tok",
            foreground=theme_dict["err_tok"],
            background="",
            font=("Consolas", 11),
        )
        self.editor.tag_raise("err_tok")

    def _find_unclosed_spans(self, text):
        spans = []
        bracket_stack = []
        i = 0
        n = len(text)
        while i < n:
            ch = text[i]
            if ch == "/" and i + 1 < n and text[i + 1] == "/":
                nl = text.find("\n", i)
                i = n if nl == -1 else nl + 1
                continue
            if ch == "#":
                nl = text.find("\n", i)
                i = n if nl == -1 else nl + 1
                continue

            if ch in ('"', "'"):
                q = ch
                start_q = i
                i += 1
                closed = False
                while i < n:
                    c = text[i]
                    if c == "\\" and i + 1 < n:
                        i += 2
                        continue
                    if c == "\n":
                        break
                    if c == q:
                        closed = True
                        i += 1
                        break
                    i += 1
                if not closed:
                    spans.append((start_q, i))
                continue

            if ch in ("(", "["):
                bracket_stack.append((ch, i))
            elif ch in (")", "]"):
                expected = "(" if ch == ")" else "["
                if bracket_stack and bracket_stack[-1][0] == expected:
                    bracket_stack.pop()
                else:
                    spans.append((i, i + 1))
            i += 1

        for _, open_idx in bracket_stack:
            nl = text.find("\n", open_idx)
            end_span = n if nl == -1 else nl
            spans.append((open_idx, max(open_idx + 1, end_span)))

        return spans

    def highlight_syntax(self):
        self._highlight_job = None
        all_tags = ("string", "number", "comment", "directive", "keyword", "skip_kw", "builtin", "variable", "err_tok")
        for tag in all_tags:
            self.editor.tag_remove(tag, "1.0", tk.END)

        text = self.editor.get("1.0", "end-1c")
        token_pattern = re.compile(
            r"(?P<directive>^\s*#\s*(?:math|GUI|os|sound|time|control)\b)"
            r"|(?P<comment>//[^\n]*|#[^\n]*)"
            r'|(?P<string>"(?:\\.|[^"\\])*")'
            r"|(?P<string2>'(?:\\.|[^'\\])*')"
            r"|(?P<skip_call>\b(?P<skip_word>skip)\s*\(\s*(?P<skip_err>[^)\n]+?)\s*\))"
            r"|(?P<skip_only>\bskip\b)"
            r"|(?P<number>\b\d+(?:\.\d+)?\b)"
            r"|(?P<keyword>\b(?:repeat|while|for|in|if|else if|else|print|forever|define|return|break|and|or|not|True|False)\b)"
            r"|(?P<builtin>\b(?:input|str|int|float|decimal|round|set_prec|prec|min|max|avg|arrange|len|abs|range|math|GUI|os|sound|time|control|ifpresskey|pressed|on_release)\b)"
            r"|(?P<variable>\b[A-Za-z_][A-Za-z0-9_]*\b)",
            re.MULTILINE,
        )

        for match in token_pattern.finditer(text):
            grp = match.lastgroup
            if not grp:
                continue
            if grp in ("skip_call", "skip_word", "skip_err"):
                s1, e1 = match.span("skip_word")
                s2, e2 = match.span("skip_err")
                self.editor.tag_add("skip_kw", f"1.0 + {s1} chars", f"1.0 + {e1} chars")
                self.editor.tag_add("err_tok", f"1.0 + {s2} chars", f"1.0 + {e2} chars")
                continue
            if grp == "skip_only":
                tag = "skip_kw"
            elif grp == "string2":
                tag = "string"
            else:
                tag = grp
            start_idx = f"1.0 + {match.start()} chars"
            end_idx = f"1.0 + {match.end()} chars"
            self.editor.tag_add(tag, start_idx, end_idx)

        for s_idx, e_idx in self._find_unclosed_spans(text):
            self.editor.tag_add("err_tok", f"1.0 + {s_idx} chars", f"1.0 + {e_idx} chars")
        self.editor.tag_raise("err_tok")


class EascoIDE:
    def __init__(self, root):
        self.root = root
        self.root.title("Easco IDE")
        self.root.geometry("940x690")

        saved_cfg = load_ide_config()
        self.theme_mode = saved_cfg["theme_mode"]
        self.lang = saved_cfg["lang"]

        self.cursor_line = 1
        self.cursor_col = 1
        self.tabs = {}

        self.top_bar = tk.Frame(root, padx=6, pady=6)
        self.top_bar.pack(fill=tk.X)

        self.btn_new_tab = tk.Button(self.top_bar, command=self.add_tab)
        self.btn_new_tab.pack(side=tk.LEFT, padx=2)

        self.btn_close_tab = tk.Button(self.top_bar, command=self.close_current_tab)
        self.btn_close_tab.pack(side=tk.LEFT, padx=2)

        self.btn_open = tk.Button(self.top_bar, command=self.open_file)
        self.btn_open.pack(side=tk.LEFT, padx=(8, 2))

        self.btn_save = tk.Button(self.top_bar, command=self.save_file)
        self.btn_save.pack(side=tk.LEFT, padx=2)

        self.btn_run = tk.Button(self.top_bar, command=self.run_script)
        self.btn_run.pack(side=tk.LEFT, padx=8)

        self.btn_theme = tk.Button(self.top_bar, command=self.toggle_theme)
        self.btn_theme.pack(side=tk.LEFT, padx=2)

        self.btn_setting = tk.Button(self.top_bar, command=self.open_setting)
        self.btn_setting.pack(side=tk.LEFT, padx=2)

        self.lbl_file_title = tk.Label(self.top_bar)
        self.lbl_file_title.pack(side=tk.LEFT, padx=(10, 4))

        self.file_label = tk.Label(self.top_bar)
        self.file_label.pack(side=tk.LEFT)

        self.notebook = ttk.Notebook(root)
        self.notebook.pack(fill=tk.BOTH, expand=True, padx=6, pady=(0, 4))
        self.notebook.bind("<<NotebookTabChanged>>", self._on_tab_changed)

        self.out_header = tk.Frame(root)
        self.out_header.pack(fill=tk.X, padx=6)

        self.lbl_out = tk.Label(self.out_header, anchor="w")
        self.lbl_out.pack(side=tk.LEFT)

        self.lbl_pos = tk.Label(self.out_header, anchor="e")
        self.lbl_pos.pack(side=tk.RIGHT)

        self.console = scrolledtext.ScrolledText(root, height=9, font=("Consolas", 10))
        self.console.pack(fill=tk.BOTH, expand=False, padx=6, pady=(0, 6))
        self.console.tag_configure("err", foreground="#ff6b6b")

        self.add_tab(content=DEFAULT_CODE)
        self.apply_language()
        self.apply_theme()

    def _persist_settings(self):
        save_ide_config({"theme_mode": self.theme_mode, "lang": self.lang})

    def set_cursor_position(self, line, col):
        self.cursor_line = line
        self.cursor_col = col
        self.lbl_pos.config(text=self.t("line_col", line=line, col=col))

    def t(self, key, **kwargs):
        template = LANG_TEXT[self.lang][key]
        return template.format(**kwargs) if kwargs else template

    def current_tab(self):
        sel = self.notebook.select()
        return self.tabs.get(sel) if sel else None

    def add_tab(self, title=None, content="", file_path=None):
        tab_title = title or self.t("untitled")
        tab = EditorTab(self.notebook, self, title=tab_title, content=content)
        tab.file_path = file_path
        self.notebook.add(tab.frame, text=tab_title)
        self.tabs[str(tab.frame)] = tab
        self.notebook.select(tab.frame)
        tab.apply_theme(THEMES[self.theme_mode])
        tab.highlight_syntax()
        self._update_file_label()
        return tab

    def close_current_tab(self):
        tab = self.current_tab()
        if not tab:
            return
        if len(self.tabs) == 1:
            tab.editor.delete("1.0", tk.END)
            tab.file_path = None
            tab.title = self.t("untitled")
            self.notebook.tab(tab.frame, text=tab.title)
            tab.redraw_gutter()
            tab.highlight_syntax()
            self._update_file_label()
            return
        frame_id = str(tab.frame)
        self.notebook.forget(tab.frame)
        self.tabs.pop(frame_id, None)
        self._update_file_label()

    def _on_tab_changed(self, event=None):
        tab = self.current_tab()
        if tab:
            tab.redraw_gutter()
            tab.update_status()
            tab.highlight_syntax()
        self._update_file_label()

    def _update_file_label(self):
        tab = self.current_tab()
        if not tab:
            self.file_label.config(text=self.t("untitled"))
            return
        self.file_label.config(text=tab.file_path or self.t("untitled"))

    def apply_language(self):
        self.btn_new_tab.config(text=self.t("new_tab"))
        self.btn_close_tab.config(text=self.t("close_tab"))
        self.btn_open.config(text=self.t("open"))
        self.btn_save.config(text=self.t("save"))
        self.btn_run.config(text=self.t("run"))
        self.btn_setting.config(text=self.t("setting"))
        self.lbl_file_title.config(text=self.t("file_lbl"))
        self.lbl_out.config(text=self.t("output_lbl"))
        self.lbl_pos.config(text=self.t("line_col", line=self.cursor_line, col=self.cursor_col))
        self.btn_theme.config(
            text=self.t("theme_light") if self.theme_mode == "dark" else self.t("theme_dark")
        )
        for frame_id, tab in self.tabs.items():
            if not tab.file_path and tab.title in (
                "untitled",
                LANG_TEXT["en"]["untitled"],
                LANG_TEXT["vi"]["untitled"],
            ):
                tab.title = self.t("untitled")
                self.notebook.tab(frame_id, text=tab.title)
        self._update_file_label()

    def open_setting(self):
        win = tk.Toplevel(self.root)
        win.title(self.t("setting_title"))
        win.geometry("260x130")
        win.resizable(False, False)
        win.transient(self.root)
        win.grab_set()

        t = THEMES[self.theme_mode]
        win.configure(bg=t["bar_bg"])

        lbl = tk.Label(win, text=self.t("lang_label"), bg=t["bar_bg"], fg=t["fg"])
        lbl.pack(pady=(14, 6))

        lang_var = tk.StringVar(value=self.lang)

        def save_and_close():
            self.lang = lang_var.get()
            self.apply_language()
            self._persist_settings()
            win.destroy()

        for text_lbl, val in (("English", "en"), ("Tiếng Việt", "vi")):
            tk.Radiobutton(
                win,
                text=text_lbl,
                variable=lang_var,
                value=val,
                bg=t["bar_bg"],
                fg=t["fg"],
                selectcolor=t["bg"],
                activebackground=t["bar_bg"],
                activeforeground=t["fg"],
            ).pack()

        tk.Button(
            win, text=self.t("close"), command=save_and_close, bg=t["btn_bg"], fg=t["fg"]
        ).pack(pady=8)

    def apply_theme(self):
        t = THEMES[self.theme_mode]
        self.root.configure(bg=t["bar_bg"])
        self.top_bar.configure(bg=t["bar_bg"])
        self.out_header.configure(bg=t["bar_bg"])

        for btn in (
            self.btn_new_tab,
            self.btn_close_tab,
            self.btn_open,
            self.btn_save,
            self.btn_run,
            self.btn_theme,
            self.btn_setting,
        ):
            btn.configure(
                bg=t["btn_bg"],
                fg=t["fg"],
                activebackground=t["bg"],
                activeforeground=t["fg"],
            )

        for lbl in (self.lbl_file_title, self.file_label, self.lbl_out, self.lbl_pos):
            lbl.configure(bg=t["bar_bg"], fg=t["fg"])

        self.console.configure(
            bg=t["console_bg"], fg=t["console_fg"], insertbackground=t["insert"]
        )
        self.console.tag_configure("err", foreground=t["error_fg"])

        for tab in self.tabs.values():
            tab.apply_theme(t)

        self.btn_theme.config(
            text=self.t("theme_light") if self.theme_mode == "dark" else self.t("theme_dark")
        )

    def toggle_theme(self):
        self.theme_mode = "light" if self.theme_mode == "dark" else "dark"
        self.apply_theme()
        self._persist_settings()
        for tab in self.tabs.values():
            tab.highlight_syntax()

    def append_output(self, msg, is_error=False):
        if is_error:
            self.console.insert(tk.END, str(msg) + "\n", "err")
        else:
            self.console.insert(tk.END, str(msg) + "\n")
        self.console.see(tk.END)

    def ask_input(self, prompt):
        return simpledialog.askstring(
            self.t("input_title"),
            prompt or self.t("input_prompt"),
            parent=self.root,
        )

    def open_file(self):
        path = filedialog.askopenfilename(
            filetypes=[("Easco files (*.ec)", "*.ec"), ("All files", "*.*")]
        )
        if path:
            with open(path, "r", encoding="utf-8") as f:
                content = f.read()

            tab = self.current_tab()
            if tab and not tab.file_path and not tab.editor.get("1.0", "end-1c").strip():
                tab.editor.delete("1.0", tk.END)
                tab.editor.insert("1.0", content)
                tab.editor.edit_modified(False)
                tab.file_path = path
                tab.title = _pyos.path.basename(path)
                self.notebook.tab(tab.frame, text=tab.title)
                tab.redraw_gutter()
                tab.update_status()
                tab.highlight_syntax()
            else:
                self.add_tab(title=_pyos.path.basename(path), content=content, file_path=path)
            self._update_file_label()

    def save_file(self):
        tab = self.current_tab()
        if not tab:
            return
        path = tab.file_path
        if not path:
            path = filedialog.asksaveasfilename(
                defaultextension=".ec",
                initialfile="script.ec",
                filetypes=[("Easco files (*.ec)", "*.ec"), ("All files", "*.*")],
            )
        if path:
            with open(path, "w", encoding="utf-8") as f:
                f.write(tab.editor.get("1.0", "end-1c"))
            tab.file_path = path
            tab.title = _pyos.path.basename(path)
            self.notebook.tab(tab.frame, text=tab.title)
            self._update_file_label()
            messagebox.showinfo(self.t("saved_title"), self.t("saved_msg"))

    def run_script(self):
        tab = self.current_tab()
        if not tab:
            return
        self.console.delete("1.0", tk.END)
        self.root.update_idletasks()
        code = tab.editor.get("1.0", tk.END)
        tab_dir = _pyos.path.dirname(tab.file_path) if tab.file_path else None
        runtime = EascoRuntime(
            output_callback=lambda m: self.append_output(m, is_error=False),
            input_callback=self.ask_input,
            lang=self.lang,
            precision=DEFAULT_PREC,
            time_limit=DEFAULT_TIME_LIMIT_SEC,
            base_dir=tab_dir,
        )

        try:
            runtime.run_code(code)
        except Exception as err:
            self.append_output(f"[!] {err}", is_error=True)


if __name__ == "__main__":
    root = tk.Tk()
    EascoIDE(root)
    root.mainloop()