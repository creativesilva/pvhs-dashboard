#!/usr/bin/env python3
"""Seating Grid: read an UNNUMBERED Aeries seating-chart screen capture and say which seat
number each occupied cell is, using Mr. Silva's room templates.

How it works
  1. Find the chart's gray grid lines (columns and rows) in the image.
  2. A cell is OCCUPIED when the top of the cell has the yellow Aeries name band.
  3. Each occupied (row, col) is looked up in the room map below to get the seat number.

The room maps come from "Seating Chart Logic Room 322.png" and "Seating Chart Logic Room 331.png"
(Drive: Attendance Manager (Seating Chart)). Periods 1, 4, 5, 6, 7 = Room 322. Period 2 = Room 331.
No student data lives in this file. Names are read from the image by Claude and matched to the
roster by student ID; only seat numbers flow back to the Attendance Manager.

Usage:  python3 seating_grid.py <image.png> <period>      -> JSON {room, cells:[{row,col,seat}]}
"""
import json, sys
import numpy as np
from PIL import Image

PERIOD_ROOM = {'1': '322', '4': '322', '5': '322', '6': '322', '7': '322', '2': '331'}

# (row, col) -> seat, 1-based, row 1 = top of the chart image. 'T' = Mr. Silva's desk.
ROOM_MAP = {
    '322': {  # 10 columns x 7 rows
        (1, 4): 23, (1, 5): 14, (1, 7): 13, (1, 8): 5, (1, 10): 4,
        (2, 1): 25, (2, 2): 24, (2, 4): 22, (2, 5): 15, (2, 7): 12, (2, 8): 6, (2, 10): 3,
        (3, 4): 21, (3, 5): 16, (3, 7): 11, (3, 8): 7, (3, 10): 2,
        (4, 1): 27, (4, 2): 26, (4, 4): 20, (4, 5): 17, (4, 7): 10, (4, 8): 8, (4, 10): 1,
        (5, 1): 29, (5, 2): 28, (5, 4): 19, (5, 5): 18, (5, 7): 9,
        (7, 1): 30, (7, 10): 'T',
    },
    '331': {  # 10 columns x 6 rows
        **{(1, c): 15 - c for c in range(1, 11)},            # 14 .. 5, left to right
        (2, 10): 4,
        **{(3, c): 14 + c for c in range(1, 9)}, (3, 10): 3,  # 15 .. 22
        **{(4, c): 31 - c for c in range(1, 9)}, (4, 10): 2,  # 30 .. 23
        (5, 10): 1,
        (6, 1): 'T',
    },
}
ROOM_SHAPE = {'322': (7, 10), '331': (6, 10)}


def _lines(mask_1d, n_cells, length):
    """Pick n_cells+1 grid-line positions from a 1-D 'how much of this line is gray' profile."""
    idx = np.where(mask_1d > 0.45)[0]
    groups, cur = [], [idx[0]] if len(idx) else []
    for i in idx[1:]:
        if i - cur[-1] <= 3: cur.append(i)
        else: groups.append(int(np.mean(cur))); cur = [i]
    if cur: groups.append(int(np.mean(cur)))
    if len(groups) < 2:                     # no grid found: fall back to an even split
        return [round(i * (length - 1) / n_cells) for i in range(n_cells + 1)]
    if len(groups) < n_cells + 1:           # capture cropped short (e.g. bottom row cut off):
        return groups                       # keep the real lines, anchored at the top-left
    # keep the n_cells+1 lines that best match the strongest outer frame
    return groups if len(groups) == n_cells + 1 else _best_subset(groups, n_cells)


def _best_subset(groups, n_cells):
    lo, hi = groups[0], groups[-1]
    out = [lo]
    for k in range(1, n_cells):
        target = lo + (hi - lo) * k / n_cells
        out.append(min(groups, key=lambda g: abs(g - target)))
    return out + [hi]


def read_grid(path, period):
    room = PERIOD_ROOM[str(int(str(period)))]
    nrows, ncols = ROOM_SHAPE[room]
    a = np.asarray(Image.open(path).convert('RGB')).astype(int)
    r, g, b = a[..., 0], a[..., 1], a[..., 2]
    gray = (abs(r - g) < 12) & (abs(g - b) < 12) & (r > 170) & (r < 232)
    yellow = (r > 235) & (g > 235) & (b < 225) & (b > 150)
    h, w = gray.shape
    xs = _lines(gray.mean(axis=0), ncols, w)
    # rows are not equal height (Aeries shrinks empty bottom rows), so detect them
    ys = _lines(gray.mean(axis=1), nrows, h)
    cells = []
    for ri in range(len(ys) - 1):
        for ci in range(len(xs) - 1):
            x0, x1, y0, y1 = xs[ci], xs[ci + 1], ys[ri], ys[ri + 1]
            band = yellow[y0:y0 + max(8, (y1 - y0) // 5), x0 + 4:x1 - 4]
            if band.size and band.mean() > 0.25:
                seat = ROOM_MAP[room].get((ri + 1, ci + 1))
                cells.append({'row': ri + 1, 'col': ci + 1, 'seat': seat,
                              'box': [int(x0), int(y0), int(x1), int(y1)]})
    return {'room': room, 'cols': xs, 'rows': ys, 'cells': cells}


if __name__ == '__main__':
    res = read_grid(sys.argv[1], sys.argv[2])
    bad = [c for c in res['cells'] if c['seat'] in (None, 'T')]
    print(json.dumps({'room': res['room'], 'occupied': len(res['cells']),
                      'off_map': bad, 'cells': [(c['row'], c['col'], c['seat']) for c in res['cells']]}))
