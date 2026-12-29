#Tetris Game
import os
import random
import time
import tkinter as tk
from collections import deque

# -----------------------------------------------------------------------------
# ค่าคงที่ของเกม
# -----------------------------------------------------------------------------
COLS, ROWS = 10, 20
HIDDEN = 2 
TOTAL_ROWS = ROWS + HIDDEN
FPS = 60
NEXT_COUNT = 3

DAS_MS = 150
ARR_MS = 40
SOFT_DROP_MS = 35
LOCK_DELAY_MS = 500
SOFT_LOCK_MS = 100
MAX_LOCK_RESETS = 15
LINE_CLEAR_MS = 300
GAME_OVER_LOCK_MS = 700

LINE_POINTS = (0, 40, 100, 300, 1200)
LINES_PER_LEVEL = 10
GRAVITY_FRAMES = [48, 43, 38, 33, 28, 23, 18, 13, 8, 6,
                  5, 5, 5, 4, 4, 4, 3, 3, 3,
                  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
                  1]

# สี RGB (จะแปลงเป็น 0..1 ตอนวาด)
BG = (12, 14, 22)
WELL = (17, 20, 31)
GRID = (29, 34, 51)
PANEL = (22, 26, 40)
PANEL_EDGE = (46, 54, 82)
TEXT = (232, 236, 245)
TEXT_DIM = (128, 138, 164)
ACCENT = (255, 205, 70)
HELD_GRAY = (84, 90, 108)

SHAPES = {
    "I": ("....", "XXXX", "....", "...."),
    "O": (".XX.", ".XX.", "....", "...."),
    "T": (".X.", "XXX", "..."),
    "S": (".XX", "XX.", "..."),
    "Z": ("XX.", ".XX", "..."),
    "J": ("X..", "XXX", "..."),
    "L": ("..X", "XXX", "..."),
}

COLORS = {
    "I": (0, 220, 235),
    "O": (245, 215, 40),
    "T": (175, 85, 225),
    "S": (85, 210, 95),
    "Z": (235, 75, 75),
    "J": (75, 115, 240),
    "L": (245, 150, 55),
}


def build_rotations(rows):
    n = len(rows)
    cells = [(x, y) for y, row in enumerate(rows)
             for x, ch in enumerate(row) if ch == "X"]
    states = [tuple(cells)]
    for _ in range(3):
        cells = [(n - 1 - y, x) for x, y in cells]
        states.append(tuple(cells))
    return tuple(states)


ROTATIONS = {kind: build_rotations(rows) for kind, rows in SHAPES.items()}
ROTATIONS["O"] = (ROTATIONS["O"][0],) * 4

# SRS wall kick tables: dy เป็นบวกหมายถึงเตะขึ้นด้านบน
KICKS_JLSTZ = {
    (0, 1): [(0, 0), (-1, 0), (-1, 1), (0, -2), (-1, -2)],
    (1, 0): [(0, 0), (1, 0), (1, -1), (0, 2), (1, 2)],
    (1, 2): [(0, 0), (1, 0), (1, -1), (0, 2), (1, 2)],
    (2, 1): [(0, 0), (-1, 0), (-1, 1), (0, -2), (-1, -2)],
    (2, 3): [(0, 0), (1, 0), (1, 1), (0, -2), (1, -2)],
    (3, 2): [(0, 0), (-1, 0), (-1, -1), (0, 2), (-1, 2)],
    (3, 0): [(0, 0), (-1, 0), (-1, -1), (0, 2), (-1, 2)],
    (0, 3): [(0, 0), (1, 0), (1, 1), (0, -2), (1, -2)],
}
KICKS_I = {
    (0, 1): [(0, 0), (-2, 0), (1, 0), (-2, -1), (1, 2)],
    (1, 0): [(0, 0), (2, 0), (-1, 0), (2, 1), (-1, -2)],
    (1, 2): [(0, 0), (-1, 0), (2, 0), (-1, 2), (2, -1)],
    (2, 1): [(0, 0), (1, 0), (-2, 0), (1, -2), (-2, 1)],
    (2, 3): [(0, 0), (2, 0), (-1, 0), (2, 1), (-1, -2)],
    (3, 2): [(0, 0), (-2, 0), (1, 0), (-2, -1), (1, 2)],
    (3, 0): [(0, 0), (1, 0), (-2, 0), (1, -2), (-2, 1)],
    (0, 3): [(0, 0), (-1, 0), (2, 0), (-1, 2), (2, -1)],
}
# -----------------------------------------------------------------------------
# ตรรกะเกม (ไม่ขึ้นกับหน้าต่างเกม)
# -----------------------------------------------------------------------------
class Piece:
    __slots__ = ("kind", "rot", "x", "y")

    def __init__(self, kind):
        self.kind = kind
        self.rot = 0
        self.x = 3
        self.y = 0

    def cells(self):
        return [(self.x + cx, self.y + cy)
                for cx, cy in ROTATIONS[self.kind][self.rot]]


class Tetris:
    def __init__(self, seed=None):
        self.rng = random.Random(seed)
        self.reset()

    def reset(self):
        self.board = [[None] * COLS for _ in range(TOTAL_ROWS)]
        self.bag = []
        self.queue = deque(self._draw() for _ in range(NEXT_COUNT))
        self.piece = None
        self.hold = None
        self.can_hold = True
        self.score = 0
        self.lines = 0
        self.level = 1
        self.game_over = False
        self.soft_drop = False
        self.clearing_rows = []
        self.clear_timer = 0
        self.gravity_acc = 0
        self.lock_timer = 0
        self.lock_resets = 0
        self.lowest_y = 0
        self.spawn()

    def _draw(self):
        if not self.bag:
            self.bag = list(SHAPES)
            self.rng.shuffle(self.bag)
        return self.bag.pop()

    def _next_kind(self):
        kind = self.queue.popleft()
        self.queue.append(self._draw())
        return kind

    def spawn(self, kind=None):
        if kind is None:
            kind = self._next_kind()
        piece = Piece(kind)
        self.piece = piece
        self.gravity_acc = 0
        self.lock_timer = 0
        self.lock_resets = 0
        if self._collides(piece):
            self.game_over = True
            return False
        if not self._collides(piece, dy=1):
            piece.y += 1
        self.lowest_y = piece.y
        return True

    def _collides(self, piece, dx=0, dy=0, rot=None):
        rot = piece.rot if rot is None else rot
        for cx, cy in ROTATIONS[piece.kind][rot]:
            x, y = piece.x + cx + dx, piece.y + cy + dy
            if x < 0 or x >= COLS or y < 0 or y >= TOTAL_ROWS:
                return True
            if self.board[y][x] is not None:
                return True
        return False

    def _grounded(self):
        return self._collides(self.piece, dy=1)

    def _active(self):
        return (self.piece is not None and not self.game_over
                and not self.clearing_rows)

    def ghost_y(self):
        p = self.piece
        dy = 0
        while not self._collides(p, dy=dy + 1):
            dy += 1
        return p.y + dy

    def _touch(self):
        if self._grounded() and self.lock_resets < MAX_LOCK_RESETS:
            self.lock_timer = 0
            self.lock_resets += 1

    def move(self, dx):
        if not self._active() or self._collides(self.piece, dx=dx):
            return False
        self.piece.x += dx
        self._touch()
        return True

    def rotate(self, direction):
        if not self._active() or self.piece.kind == "O":
            return False
        p = self.piece
        new_rot = (p.rot + direction) % 4
        kicks = (KICKS_I if p.kind == "I" else KICKS_JLSTZ)[(p.rot, new_rot)]
        for kx, ky in kicks:
            if not self._collides(p, dx=kx, dy=-ky, rot=new_rot):
                p.x += kx
                p.y -= ky
                p.rot = new_rot
                self._touch()
                return True
        return False

    def _step_down(self):
        self.piece.y += 1
        if self.piece.y > self.lowest_y:
            self.lowest_y = self.piece.y
            self.lock_resets = 0

    def soft_drop_step(self):
        if not self._active() or self._grounded():
            return False
        self._step_down()
        self.score += 1
        return True

    def hard_drop(self):
        if not self._active():
            return 0
        dist = self.ghost_y() - self.piece.y
        self.piece.y += dist
        self.score += 2 * dist
        self.lock_piece()
        return dist

    def hold_piece(self):
        if not self._active() or not self.can_hold:
            return False
        current = self.piece.kind
        if self.hold is None:
            self.hold = current
            self.spawn()
        else:
            swap, self.hold = self.hold, current
            self.spawn(swap)
        self.can_hold = False
        return True

    def lock_piece(self):
        p = self.piece
        above_skyline = True
        for x, y in p.cells():
            self.board[y][x] = p.kind
            if y >= HIDDEN:
                above_skyline = False
        self.piece = None
        self.can_hold = True
        full = [y for y in range(TOTAL_ROWS)
                if all(cell is not None for cell in self.board[y])]
        if full:
            self.clearing_rows = full
            self.clear_timer = 0
            self.score += LINE_POINTS[len(full)] * self.level
            self.lines += len(full)
            self.level = 1 + self.lines // LINES_PER_LEVEL
        elif above_skyline:
            self.game_over = True
        else:
            self.spawn()

    def _finish_clear(self):
        for y in sorted(self.clearing_rows):
            del self.board[y]
            self.board.insert(0, [None] * COLS)
        self.clearing_rows = []
        self.clear_timer = 0
        self.spawn()

    def gravity_interval(self):
        frames = GRAVITY_FRAMES[min(self.level, len(GRAVITY_FRAMES)) - 1]
        return frames * 1000.0 / 60.0

    def update(self, dt_ms):
        if self.game_over:
            return
        if self.clearing_rows:
            self.clear_timer += dt_ms
            if self.clear_timer >= LINE_CLEAR_MS:
                self._finish_clear()
            return
        if self.piece is None:
            return
        if self._grounded():
            self.gravity_acc = 0
            self.lock_timer += dt_ms
            limit = SOFT_LOCK_MS if self.soft_drop else LOCK_DELAY_MS
            if self.lock_timer >= limit:
                self.lock_piece()
            return
        self.lock_timer = 0
        interval = self.gravity_interval()
        if self.soft_drop:
            interval = min(interval, SOFT_DROP_MS)
        self.gravity_acc += dt_ms
        while self.gravity_acc >= interval and not self._grounded():
            self.gravity_acc -= interval
            self._step_down()
            if self.soft_drop:
                self.score += 1


# -----------------------------------------------------------------------------
# ส่วนแสดงผล Tkinter
# -----------------------------------------------------------------------------
def hex_color(rgb):
    return "#{:02x}{:02x}{:02x}".format(*rgb)


class TetrisApp:
    MENU, PLAYING, PAUSED, OVER = "menu", "playing", "paused", "over"

    def __init__(self):
        self.root = tk.Tk()
        self.root.title("Tetris Classic")
        self.root.geometry("920x760")
        self.root.minsize(720, 640)
        self.root.configure(bg=hex_color(BG))

        self.game = Tetris()
        self.state = self.MENU
        self.high_score_file = os.path.join(
            os.path.expanduser("~"), ".tetris_classic_highscore.txt"
        )
        self.high_score = self.load_high_score()
        self.new_best = False

        self.left = False
        self.right = False
        self.held_dir = 0
        self.das_timer = 0
        self.das_charged = False
        self.last_tick = time.monotonic()

        self.canvas = tk.Canvas(
            self.root,
            bg=hex_color(BG),
            highlightthickness=0,
            borderwidth=0,
        )
        self.canvas.pack(fill="both", expand=True, padx=8, pady=(8, 4))
        self.canvas.bind("<Configure>", lambda _event: self.redraw())

        controls = tk.Frame(self.root, bg=hex_color(BG))
        controls.pack(fill="x", padx=8, pady=(0, 8))
        for column in range(4):
            controls.grid_columnconfigure(column, weight=1, uniform="control")

        def make_button(row, column, label, command=None,
                        on_press=None, on_release=None):
            button = tk.Button(
                controls,
                text=label,
                command=command or (lambda: None),
                font=("Segoe UI", 11, "bold"),
                fg=hex_color(TEXT),
                bg="#222a40",
                activeforeground=hex_color(TEXT),
                activebackground="#34415f",
                relief="flat",
                bd=0,
                padx=6,
                pady=9,
                takefocus=False,
            )
            button.grid(
                row=row, column=column, sticky="ew", padx=3, pady=3
            )
            if on_press:
                button.bind(
                    "<ButtonPress-1>",
                    lambda _event: on_press(),
                )
                button.bind(
                    "<ButtonRelease-1>",
                    lambda _event: on_release() if on_release else None,
                )
            return button

        make_button(
            0, 0, "LEFT",
            on_press=lambda: self.press_dir(-1),
            on_release=lambda: self.release_dir(-1),
        )
        make_button(
            0, 1, "DOWN",
            on_press=self.press_down,
            on_release=self.release_down,
        )
        make_button(
            0, 2, "RIGHT",
            on_press=lambda: self.press_dir(1),
            on_release=lambda: self.release_dir(1),
        )
        make_button(0, 3, "ROTATE", lambda: self.game.rotate(1))
        make_button(1, 0, "ROTATE BACK", lambda: self.game.rotate(-1))
        make_button(1, 1, "HOLD", self.game.hold_piece)
        make_button(1, 2, "DROP", self.game.hard_drop)
        make_button(1, 3, "START / PAUSE", self.start_pause)

        self.root.bind_all("<KeyPress>", self.on_key_down)
        self.root.bind_all("<KeyRelease>", self.on_key_up)
        self.root.protocol("WM_DELETE_WINDOW", self.close)
        self.root.after(0, self.redraw)
        self.root.after(16, self.tick)

    def load_high_score(self):
        try:
            with open(self.high_score_file, "r", encoding="utf-8") as file:
                return max(0, int(file.read().strip() or 0))
        except (OSError, ValueError, TypeError):
            return 0

    def save_high_score(self):
        try:
            with open(self.high_score_file, "w", encoding="utf-8") as file:
                file.write(str(int(self.high_score)))
        except OSError:
            pass

    def commit_high_score(self):
        if self.game.score > self.high_score:
            self.high_score = self.game.score
            self.save_high_score()

    def _reset_input(self):
        self.left = False
        self.right = False
        self.held_dir = 0
        self.das_timer = 0
        self.das_charged = False
        self.game.soft_drop = False

    def start_game(self):
        self.game.reset()
        self._reset_input()
        self.new_best = False
        self.state = self.PLAYING
        self.redraw()

    def start_pause(self):
        if self.state in (self.MENU, self.OVER):
            self.start_game()
        elif self.state == self.PLAYING:
            self.state = self.PAUSED
            self._reset_input()
        else:
            self.state = self.PLAYING
            self._reset_input()
        self.redraw()

    def press_dir(self, direction):
        if self.state != self.PLAYING:
            return
        already_held = self.left if direction < 0 else self.right
        if already_held and self.held_dir == direction:
            return
        if direction < 0:
            self.left = True
        else:
            self.right = True
        self.held_dir = direction
        self.das_timer = 0
        self.das_charged = False
        self.game.move(direction)

    def release_dir(self, direction):
        if direction < 0:
            self.left = False
            if self.held_dir < 0:
                self.held_dir = 1 if self.right else 0
                self.das_timer = 0
                self.das_charged = False
        else:
            self.right = False
            if self.held_dir > 0:
                self.held_dir = -1 if self.left else 0
                self.das_timer = 0
                self.das_charged = False

    def press_down(self):
        if self.state == self.PLAYING:
            self.game.soft_drop = True
            self.game.soft_drop_step()

    def release_down(self):
        self.game.soft_drop = False

    def _update_das(self, dt_ms):
        if not self.held_dir:
            return
        self.das_timer += dt_ms
        if not self.das_charged:
            if self.das_timer < DAS_MS:
                return
            self.das_charged = True
            self.das_timer = ARR_MS
        while self.das_timer >= ARR_MS:
            self.das_timer -= ARR_MS
            if not self.game.move(self.held_dir):
                self.das_timer = 0
                break

    def tick(self):
        now = time.monotonic()
        dt_ms = min((now - self.last_tick) * 1000, 50)
        self.last_tick = now

        if self.state == self.PLAYING:
            self._update_das(dt_ms)
            self.game.update(dt_ms)
            if self.game.game_over:
                self.state = self.OVER
                self._reset_input()
                self.new_best = self.game.score > self.high_score
                self.commit_high_score()

        self.redraw()
        self.root.after(16, self.tick)

    def _key_name(self, event):
        name = event.keysym.lower()
        if name in ("shift_l", "shift_r"):
            return "shift"
        if name == "kp_enter":
            return "enter"
        if event.char:
            char = event.char.lower()
            if char.isprintable():
                return char
        return name

    def on_key_down(self, event):
        name = self._key_name(event)
        if name in ("enter", "space") and self.state in (self.MENU, self.OVER):
            self.start_game()
            return "break"
        if name == "escape":
            if self.state == self.PLAYING:
                self.state = self.PAUSED
                self._reset_input()
                self.redraw()
            elif self.state == self.PAUSED:
                self.state = self.PLAYING
                self._reset_input()
                self.redraw()
            else:
                self.close()
            return "break"
        if name == "p":
            self.start_pause()
            return "break"
        if name == "r":
            self.start_game()
            return "break"
        if self.state != self.PLAYING:
            return "break"

        if name in ("left", "a"):
            self.press_dir(-1)
        elif name in ("right", "d"):
            self.press_dir(1)
        elif name in ("down", "s"):
            self.press_down()
        elif name in ("up", "x", "w"):
            self.game.rotate(1)
        elif name == "z":
            self.game.rotate(-1)
        elif name in ("c", "shift"):
            self.game.hold_piece()
        elif name == "space":
            self.game.hard_drop()
        self.redraw()
        return "break"

    def on_key_up(self, event):
        name = self._key_name(event)
        if name in ("left", "a"):
            self.release_dir(-1)
        elif name in ("right", "d"):
            self.release_dir(1)
        elif name in ("down", "s"):
            self.release_down()
        return "break"

    def _layout(self):
        width = max(1, self.canvas.winfo_width())
        height = max(1, self.canvas.winfo_height())
        cell = max(
            14,
            min(30, (height - 24) // ROWS, (width - 390) // COLS),
        )
        board_width = COLS * cell
        board_height = ROWS * cell
        total_width = board_width + 366
        left_x = (width - total_width) / 2
        board_x = left_x + 168
        board_y = max(12, (height - board_height) / 2)
        right_x = board_x + board_width + 18
        return width, height, cell, left_x, board_x, board_y, right_x

    def _text(self, text, x, y, size=14, color=TEXT, anchor="nw",
              bold=False):
        font = ("Segoe UI", size, "bold" if bold else "normal")
        self.canvas.create_text(
            x, y, text=str(text), fill=hex_color(color),
            font=font, anchor=anchor,
        )

    def _panel(self, x, y, width, height, title):
        self.canvas.create_rectangle(
            x, y, x + width, y + height,
            fill=hex_color(PANEL), outline=hex_color(PANEL_EDGE), width=2,
        )
        self._text(title.upper(), x + 12, y + 9, 10, TEXT_DIM, bold=True)

    def _draw_cell(self, x, y, size, color, ghost=False):
        fill = hex_color(color)
        if ghost:
            self.canvas.create_rectangle(
                x + 3, y + 3, x + size - 3, y + size - 3,
                fill="", outline=fill, width=2,
            )
            return
        light = tuple(min(255, component + 60) for component in color)
        dark = tuple(max(0, component - 75) for component in color)
        edge = max(2, size // 8)
        self.canvas.create_rectangle(
            x, y, x + size, y + size,
            fill=fill, outline="#0b0f18", width=1,
        )
        self.canvas.create_line(
            x + 1, y + 1, x + size - 1, y + 1,
            fill=hex_color(light), width=edge,
        )
        self.canvas.create_line(
            x + 1, y + 1, x + 1, y + size - 1,
            fill=hex_color(light), width=edge,
        )
        self.canvas.create_line(
            x + 1, y + size - 1, x + size - 1, y + size - 1,
            fill=hex_color(dark), width=edge,
        )
        self.canvas.create_line(
            x + size - 1, y + 1, x + size - 1, y + size - 1,
            fill=hex_color(dark), width=edge,
        )

    def _mini_piece(self, kind, center_x, center_y, size, color=None):
        cells = ROTATIONS[kind][0]
        min_x = min(x for x, _y in cells)
        max_x = max(x for x, _y in cells)
        min_y = min(y for _x, y in cells)
        max_y = max(y for _x, y in cells)
        width = (max_x - min_x + 1) * size
        height = (max_y - min_y + 1) * size
        left = center_x - width / 2
        top = center_y - height / 2
        block_color = color or COLORS[kind]
        for x, y in cells:
            self._draw_cell(
                left + (x - min_x) * size,
                top + (y - min_y) * size,
                size,
                block_color,
            )

    def _draw_board(self, cell, board_x, board_y):
        board_width = COLS * cell
        board_height = ROWS * cell
        self.canvas.create_rectangle(
            board_x, board_y, board_x + board_width, board_y + board_height,
            fill=hex_color(WELL), outline="",
        )
        for column in range(1, COLS):
            x = board_x + column * cell
            self.canvas.create_line(
                x, board_y, x, board_y + board_height,
                fill=hex_color(GRID),
            )
        for row in range(1, ROWS):
            y = board_y + row * cell
            self.canvas.create_line(
                board_x, y, board_x + board_width, y,
                fill=hex_color(GRID),
            )

        flash = bool(self.game.clearing_rows) and (
            self.game.clear_timer // 75
        ) % 2 == 0
        for row in range(HIDDEN, TOTAL_ROWS):
            for column in range(COLS):
                kind = self.game.board[row][column]
                if kind is not None:
                    color = (
                        (255, 255, 255)
                        if flash and row in self.game.clearing_rows
                        else COLORS[kind]
                    )
                    self._draw_cell(
                        board_x + column * cell,
                        board_y + (row - HIDDEN) * cell,
                        cell,
                        color,
                    )

        piece = self.game.piece
        if piece and not self.game.game_over and self.state != self.MENU:
            ghost_y = self.game.ghost_y()
            if ghost_y != piece.y:
                for offset_x, offset_y in ROTATIONS[piece.kind][piece.rot]:
                    row = ghost_y + offset_y
                    if row < HIDDEN:
                        continue
                    self._draw_cell(
                        board_x + (piece.x + offset_x) * cell,
                        board_y + (row - HIDDEN) * cell,
                        cell,
                        COLORS[piece.kind],
                        ghost=True,
                    )
            for column, row in piece.cells():
                if row >= HIDDEN:
                    self._draw_cell(
                        board_x + column * cell,
                        board_y + (row - HIDDEN) * cell,
                        cell,
                        COLORS[piece.kind],
                    )

        self.canvas.create_rectangle(
            board_x - 2, board_y - 2,
            board_x + board_width + 2, board_y + board_height + 2,
            fill="", outline=hex_color(PANEL_EDGE), width=2,
        )

    def _draw_side_panels(self, cell, left_x, board_x, board_y, right_x):
        board_height = ROWS * cell
        left_width = 150
        right_width = 180

        self._panel(left_x, board_y, left_width, 112, "Hold")
        if self.game.hold:
            color = COLORS[self.game.hold] if self.game.can_hold else HELD_GRAY
            self._mini_piece(
                self.game.hold, left_x + left_width / 2,
                board_y + 68, max(12, cell // 2), color,
            )

        stat_y = board_y + 128
        stats = (
            ("Score", f"{self.game.score:,}"),
            ("Best", f"{max(self.high_score, self.game.score):,}"),
            ("Level", str(self.game.level)),
            ("Lines", str(self.game.lines)),
        )
        for title, value in stats:
            self._panel(left_x, stat_y, left_width, 58, title)
            self._text(
                value, left_x + left_width - 12, stat_y + 33,
                18, TEXT, anchor="e", bold=True,
            )
            stat_y += 67

        next_height = min(220, int(board_height * 0.36))
        self._panel(right_x, board_y, right_width, next_height, "Next")
        preview_size = max(10, cell // 2)
        for index, kind in enumerate(list(self.game.queue)[:NEXT_COUNT]):
            center_y = board_y + 50 + index * max(42, preview_size * 3)
            if center_y + preview_size * 2 <= board_y + next_height:
                self._mini_piece(
                    kind, right_x + right_width / 2,
                    center_y, preview_size,
                )

        help_y = board_y + next_height + 12
        help_height = max(120, board_height - next_height - 12)
        self._panel(right_x, help_y, right_width, help_height, "Controls")
        help_rows = (
            ("←  →", "Move"),
            ("↓", "Soft drop"),
            ("↑ / X", "Rotate"),
            ("Z", "Rotate back"),
            ("Space", "Hard drop"),
            ("C / Shift", "Hold"),
            ("P / Esc", "Pause"),
            ("R", "Restart"),
        )
        row_height = (help_height - 38) / len(help_rows)
        for index, (keys, action) in enumerate(help_rows):
            y = help_y + 31 + index * row_height
            self._text(keys, right_x + 12, y, 11, TEXT, bold=True)
            self._text(
                action, right_x + right_width - 12, y,
                10, TEXT_DIM, anchor="ne",
            )

    def _draw_overlay(self, title, messages, board_x, board_y, cell):
        width = COLS * cell
        height = ROWS * cell
        self.canvas.create_rectangle(
            board_x, board_y, board_x + width, board_y + height,
            fill="#06080e", stipple="gray50", outline="",
        )
        center_x = board_x + width / 2
        center_y = board_y + height / 2 - 42
        self._text(
            title, center_x, center_y, max(24, cell + 10),
            TEXT, anchor="center", bold=True,
        )
        for index, (message, color) in enumerate(messages):
            self._text(
                message, center_x, center_y + 48 + index * 29,
                max(11, cell // 2), color, anchor="center",
            )

    def redraw(self):
        if not self.canvas.winfo_exists():
            return
        self.canvas.delete("all")
        width, height, cell, left_x, board_x, board_y, right_x = self._layout()
        self._draw_board(cell, board_x, board_y)
        self._draw_side_panels(cell, left_x, board_x, board_y, right_x)

        if self.state == self.MENU:
            self._draw_overlay(
                "TETRIS", [("Press START or Enter to play", TEXT)],
                board_x, board_y, cell,
            )
        elif self.state == self.PAUSED:
            self._draw_overlay(
                "PAUSED",
                [("Press P or START to resume", TEXT),
                 ("Press R to restart", TEXT_DIM)],
                board_x, board_y, cell,
            )
        elif self.state == self.OVER:
            best_line = (
                "New best!"
                if self.new_best
                else f"Best  {self.high_score:,}"
            )
            self._draw_overlay(
                "GAME OVER",
                [(f"Score  {self.game.score:,}", TEXT),
                 (best_line, ACCENT if self.new_best else TEXT_DIM),
                 ("Press START or Enter to play again", TEXT_DIM)],
                board_x, board_y, cell,
            )

    def close(self):
        self.commit_high_score()
        self.root.destroy()

    def run(self):
        self.root.mainloop()


if __name__ == "__main__":
    TetrisApp().run()
