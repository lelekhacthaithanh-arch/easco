# Hướng dẫn cơ bản ngôn ngữ E và E- Trực quan — Bilingual Basic Guide: E Language & Visual E- Studio 

## Điểm cập nhật nổi bật trong Easco- 2.3 / Key Updates in Easco- 2.3

- **[VI]** **Độ phủ 100% cho 40 ngôn ngữ:** Dịch đồng bộ toàn bộ nhãn khối lệnh, tên danh mục, menu lựa chọn xổ xuống (`▾`), chuỗi văn bản mẫu và hộp thoại hướng dẫn trên cả 40 ngôn ngữ, kèm hỗ trợ bố cục phải sang trái (`RTL`) cho tiếng Ả Rập và các ngôn ngữ RTL khác.
- **[EN]** **100% coverage across 40 languages:** Synchronized translations for block labels, category names, dropdown menus (`▾`), sample strings, and guide dialogs across all 40 languages, including right-to-left (`RTL`) layout support for Arabic and other RTL languages.

- **[VI]** **Khối thuần ngôn ngữ tự nhiên & rút gọn câu lệnh:** Loại bỏ cú pháp bán kỹ thuật trên khối, rút gọn từ nối rườm rà để khối gọn gàng hơn, và chuyển các phép toán số học sang ký hiệu trực quan (`+`, `−`, `×`, `÷`, `^`, `√`, `%`) ngay trong menu chọn nhanh.
- **[EN]** **Pure natural-language blocks & concise phrasing:** Removed semi-technical block wording, trimmed verbose connectors so blocks stay compact, and switched math operations to visual symbols (`+`, `−`, `×`, `÷`, `^`, `√`, `%`) inside quick-select dropdowns.

- **[VI]** **Biểu tượng nhỏ trên từng khối, thanh lấy khối trực quan và bản đồ thu nhỏ gọn sạch:** Mọi khối đều có biểu tượng nhỏ riêng, thanh lấy khối hiển thị hình khối bo tròn trực quan kéo thả thẳng ra vùng làm việc, và bản đồ thu nhỏ góc dưới đã bỏ thanh tiêu đề rườm rà để hiển thị bản đồ khối sắc nét hơn.
- **[EN]** **Inline icons on every block, visual block palette, and cleaner minimap:** Every block displays a dedicated small icon, the palette renders rounded visual blocks ready to drag onto the canvas, and the bottom-corner minimap removes its header bar for a cleaner block overview.

- **[VI]** **Ví dụ trò chơi hoàn chỉnh (`.ecm`):** Bổ sung ví dụ trò chơi tương tác thực tế như trò chơi tránh zombie (`tranh_zombie.ecm`) dùng cửa sổ/bảng vẽ, điều khiển phím mũi tên và âm thanh.
- **[EN]** **Complete sample game (`.ecm`):** Added a playable sample game such as zombie dodge (`tranh_zombie.ecm`) using canvas drawing, arrow-key controls, and sound effects.

---

## Phần 1: Nền tảng chung / Part 1: Core Foundations

### Cấu trúc và thụt lề / Structure and Indentation

- **[VI]** Ngôn ngữ dùng thụt lề (4 dấu cách hoặc tab) để phân cấp khối lệnh thay cho dấu ngoặc nhọn `{}`. Dấu hai chấm `:` ở cuối dòng mở đầu cho một khối lệnh (`if`, `else if`, `else`, `repeat`, `while`, `for`, `forever`, `define`). Dòng bắt đầu bằng `//` là chú thích; dòng bắt đầu bằng `#tên_thư_viện` là khai báo thư viện.
- **[EN]** The language uses indentation (4 spaces or tab) to structure blocks instead of curly braces `{}`. A trailing colon `:` opens a block (`if`, `else if`, `else`, `repeat`, `while`, `for`, `forever`, `define`). Lines starting with `//` are comments; lines starting with `#library_name` import a library.

### Biến, kiểu dữ liệu và độ chính xác số / Variables, Types and Decimal Precision

- **[VI]** Gán biến bằng dấu `=`, ví dụ `x = 10` hoặc `ten = "Easco"`. Các phép tính số mặc định sử dụng `Decimal` với độ chính xác mặc định 28 chữ số thập phân để hạn chế sai số số thực (như `0.1 + 0.2`). Có thể điều chỉnh độ chính xác qua `prec = 50` hoặc `set_prec(50)`, và ép kiểu bằng `int(...)`, `float(...)`, `decimal(...)`, `str(...)`.
- **[EN]** Assign variables using `=`, for example `x = 10` or `name = "Easco"`. Numeric operations default to `Decimal` with 28 digits of precision by default to avoid floating-point drift (such as `0.1 + 0.2`). You can set precision with `prec = 50` or `set_prec(50)`, and convert values using `int(...)`, `float(...)`, `decimal(...)`, `str(...)`.

### Toán học, làm tròn và mảng / Math, Rounding and Arrays

- **[VI]** Khi khai báo `#math`, có thể dùng `math.squareroot(x)` (căn bậc 2), `math.root[n](x)` (căn bậc n), `math.power(a, b)` (lũy thừa), `math.abs`, `math.floor`, `math.ceil`, `math.sin`, `math.cos`, `math.tan`, `math.log`, cùng hằng số `math.pi` và `math.e`. Hỗ trợ làm tròn theo bước với `round:bước(giá_trị, 'up'/'down')`, ví dụ `round:5(1000.4, 'up')`. Mảng tạo bằng `[...]`, hỗ trợ gán theo chỉ mục `a[0] = 99`, thêm `a.add(...)`, xóa `a.del(...)`, thống kê `len`, `min`, `max`, `avg`, và sắp xếp `arrange(a)`.
- **[EN]** With `#math` imported, you can use `math.squareroot(x)` (square root), `math.root[n](x)` (nth root), `math.power(a, b)` (power), `math.abs`, `math.floor`, `math.ceil`, `math.sin`, `math.cos`, `math.tan`, `math.log`, plus constants `math.pi` and `math.e`. Step rounding is supported via `round:step(value, 'up'/'down')`, e.g., `round:5(1000.4, 'up')`. Arrays are written as `[...]`, supporting index assignment `a[0] = 99`, `a.add(...)`, `a.del(...)`, `len`, `min`, `max`, `avg`, and sorting with `arrange(a)`.

### Điều khiển luồng, hàm và xử lý bỏ qua lỗi / Control Flow, Functions and Error Skipping

- **[VI]** Rẽ nhánh dùng `if ...:`, `else if ...:`, `else:`. Vòng lặp gồm `repeat n:`, `while điều_kiện:`, `for biến in dãy:`, `forever:`, và thoát vòng lặp bằng `break`. Định nghĩa hàm dùng `define tên_hàm(tham_số):` và trả giá trị bằng `return ....` Dùng `skip(TLE)` (hoặc tên lỗi/mã bỏ qua) để bỏ qua lỗi giới hạn thời gian khi chạy.
- **[EN]** Branching uses `if ...:`, `else if ...:`, `else:`. Loops include `repeat n:`, `while condition:`, `for var in iterable:`, `forever:`, with `break` to exit a loop. Functions are defined with `define func_name(params):` and return values with `return ....` Use `skip(TLE)` (or a matching error/skip token) to bypass time-limit errors during execution.

### Nhập xuất và các thư viện mở rộng / I/O and Extension Libraries

- **[VI]** Xuất dữ liệu bằng `print ...` và nhận dữ liệu từ người dùng bằng `input("lời nhắc")`. Các thư viện mở rộng gồm:
  - **`#GUI`**: tạo cửa sổ (`GUI.window`), khung vẽ (`GUI.canvas`), chữ (`.text`), nút bấm (`.button`), hình chữ nhật (`.rect`), hình bầu dục (`.oval`), nhãn vẽ (`.label`), hẹn giờ vẽ (`.after`), hộp thoại (`GUI.alert`, `GUI.warning`, `GUI.error`, `GUI.confirm`, `GUI.prompt`).
  - **`#control`**: bắt phím nhấn (`control.ifpresskey`), nhả phím (`control.on_release`), kiểm tra phím đang giữ (`control.pressed`).
  - **`#sound`**: phát tiếng bíp (`sound.beep`), nốt nhạc (`sound.note`), tệp âm thanh (`sound.play`), dừng âm thanh (`sound.stop`).
  - **`#time`**: bấm giờ và chờ (`time.start`, `time.sleep` / `time.wait`, `time.elapsed`, `time.now`, `time.clock`).
  - **`#os`**: làm việc với hệ thống và thư mục (`os.cwd`, `os.list`, `os.exists`, `os.mkdir`, `os.name`, `os.env`).

- **[EN]** Output values with `print ...` and read user input with `input("prompt")`. Extension libraries include:
  - **`#GUI`**: create windows (`GUI.window`), canvases (`GUI.canvas`), text labels (`.text`), buttons (`.button`), rectangles (`.rect`), ovals (`.oval`), canvas text (`.label`), timers (`.after`), and dialogs (`GUI.alert`, `GUI.warning`, `GUI.error`, `GUI.confirm`, `GUI.prompt`).
  - **`#control`**: handle key press (`control.ifpresskey`), key release (`control.on_release`), and held key checks (`control.pressed`).
  - **`#sound`**: play beeps (`sound.beep`), musical notes (`sound.note`), sound files (`sound.play`), and stop playback (`sound.stop`).
  - **`#time`**: timing and delays (`time.start`, `time.sleep` / `time.wait`, `time.elapsed`, `time.now`, `time.clock`).
  - **`#os`**: system and directory operations (`os.cwd`, `os.list`, `os.exists`, `os.mkdir`, `os.name`, `os.env`).

---

## Phần 2: E thường / Part 2: Plain Text E

- **[VI]** E thường là cách viết chương trình trực tiếp bằng văn bản thuần theo cú pháp E/Easco, phù hợp khi bạn muốn gõ nhanh, sửa nhanh từng dòng hoặc làm việc trên trình soạn thảo/môi trường văn bản.
- **[EN]** Plain E means writing programs directly as plain text following E/Easco syntax, ideal for fast typing, quick line edits, or working in text-based environments.

### Ví dụ chương trình E thường / Plain E Example

```text
#math
x = 0.1 + 0.2
print x
print math.root[3](27)
