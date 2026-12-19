"""Variance of tilted lattice rectangles with a rectangular Fermi sea.

The prediction integrates the translation deficits on one period of
each rational direction. The exact finite sum uses integer pair counts
recovered by a padded autocorrelation. Small samples are also checked
by direct summation over all pairs. All widths in momentum are in turns.
"""

import argparse
import itertools
from functools import lru_cache
from math import hypot, log, pi
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.fft import rfft2, irfft2, next_fast_len
from scipy.special import polygamma

TWO_PI = 2 * pi
NORMALS = ((1, 0), (1, 1), (2, 1), (3, 2), (4, 3), (7, 1), (8, 5), (11, 7))
SHIFTS = ((0, 0), (1, 0), (4, 4), (5, 2), (7, 7), (1, 6))
WIDTHS = (
    (1 / 2, 1 / 2),
    (1 / 3, 1 / 4),
    (1 / 8, 7 / 8),
    (2 / 3, 3 / 4),
    (0.985, 0.046),
    (0.252, 0.505),
    (0.3981, 0.6971),
    (0.575, 0.352),
)
NODES, WEIGHTS = np.polynomial.legendre.leggauss(32)


def tangent(v, w, h):
    a, b = abs(v[0]), abs(v[1])
    end = min(w / a if a else np.inf, h / b if b else np.inf)
    return (h * a + w * b) * log(end) - a * b * end + w * h / end


@lru_cache(None)
def periodic(slope, fractions):
    """The sum over later periods is a trigamma function."""
    s = hypot(*slope)
    period = TWO_PI * s
    widths = np.array(fractions) * TWO_PI
    grid = {0.0, 1.0}
    for n, f in zip(slope, fractions):
        for k in range(n):
            grid.update((k + x) / n for x in (0.0, f, 1 - f, 0.5))
    g = np.array(sorted(grid))
    v = np.array(slope) / s
    speed = widths[::-1] @ v
    total = speed * log(period)
    for lo, hi in zip(g[:-1], g[1:]):
        if hi - lo < 1e-14:
            continue
        u = (lo + hi + (hi - lo) * NODES) / 2
        y = np.outer(slope, u)
        dist = TWO_PI * np.abs(y - np.round(y))
        lost = np.minimum(dist, np.minimum(widths, TWO_PI - widths)[:, None])
        deficit = widths[::-1] @ lost - lost[0] * lost[1]
        if lo == 0:
            first = -v[0] * v[1]
        else:
            first = (deficit - speed * period * u) / (period * u) ** 2
        later = deficit * polygamma(1, 1 + u) / period**2
        total += period * (hi - lo) / 2 * (WEIGHTS @ (first + later))
    return total


def lengths(ab):
    s = hypot(*ab)
    return round(4 * s) / 4, max(1, round(2 * s)) / 4


@lru_cache(None)
def prediction(ab, fractions):
    s = hypot(*ab)
    w, h = (x / s for x in lengths(ab))
    sides = (h, w)
    g = np.array(fractions[::-1]) * TWO_PI
    a = np.array([ab, ab[::-1]]) / s
    t = [periodic(ab, fractions), periodic(ab[::-1], fractions)]
    leading = sides @ a @ g
    angles = a * (np.log(np.where(a > 0, a, 1.0)) + np.euler_gamma - 1.0)
    base = g @ [tangent(ax, w, h) for ax in a] + np.dot(sides, t) + sides @ angles @ g
    return leading / (TWO_PI * pi**2), base / (TWO_PI * pi**2)


def sample(ab, shift, size):
    """Use exact integers for the strict inequalities on the faces."""
    a, b = ab
    w, h = lengths(ab)
    t = np.arange(-size - 3, size + 4, dtype=np.int64) * 8
    x, y = (t + shift[0])[:, None], t + shift[1]
    mask = (abs(a * x + b * y) < round(4 * w) * size) & (abs(b * x - a * y) < round(4 * h) * size)
    i, j = np.where(mask)
    assert min(i.min(), j.min()) > 0 and max(i.max(), j.max()) < len(t) - 1
    return mask[i.min() : i.max() + 1, j.min() : j.max() + 1].copy()


def pair_table(mask):
    shape = tuple(next_fast_len(2 * j - 1, real=True) for j in mask.shape)
    z = rfft2(mask, s=shape, workers=1)
    power = z.real**2 + z.imag**2
    del z
    count = irfft2(power, s=shape, workers=1, overwrite_x=True)
    del power
    for start in range(0, len(count), 128):
        rows = count[start : start + 128]
        rounded = np.rint(rows)
        assert np.max(abs(rows - rounded)) < 1e-5
        rows[:] = rounded
    n = mask.sum()
    assert count[0, 0] == n and count.sum() == n**2 and count.min() >= 0
    return count


def weights(length, f):
    ix = np.arange(length)
    return (f * np.sinc(f * np.minimum(ix, length - ix))) ** 2


def direct(mask, p, q):
    i, j = np.where(mask)
    c = (p * q) * np.sinc(p * (i[:, None] - i)) * np.sinc(q * (j[:, None] - j))
    return len(i) * p * q - np.sum(c * c)


def run(args):
    ab, shift, size = args
    mask = sample(ab, shift, size)
    table = pair_table(mask)
    left = np.stack([weights(table.shape[0], p) for p, q in WIDTHS])
    right = np.stack([weights(table.shape[1], q) for p, q in WIDTHS])
    squares = ((left @ table) * right).sum(axis=1)
    rows = []
    for idx, (p, q) in enumerate(WIDTHS):
        value = mask.sum() * p * q - squares[idx]
        if size <= 16:
            assert abs(value - direct(mask, p, q)) < 1e-9
        slope, base = prediction(ab, (p, q))
        rows.append(
            (
                ab,
                shift,
                size,
                idx,
                int(mask.sum()),
                value / size,
                slope * log(size) + base,
                value / size - slope * log(size) - base,
            )
        )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 32, 64, 128, 256, 512])
    parser.add_argument("--out")
    opt = parser.parse_args()
    rows = []
    with ProcessPoolExecutor(max_workers=opt.jobs) as pool:
        for size in opt.sizes:
            tasks = itertools.product(NORMALS, SHIFTS, [size])
            batch = list(itertools.chain.from_iterable(pool.map(run, tasks)))
            rows.extend(batch)
            errors = np.abs([x[-1] for x in batch])
            worst = batch[np.argmax(errors)]
            ranges = [
                np.ptp([x[5] for x in batch if x[0] == ab and x[3] == band])
                for ab in NORMALS
                for band in range(len(WIDTHS))
            ]
            print(
                f"L={size:5d} tests={len(batch)} max={errors.max():.9g} "
                f"median={np.median(errors):.9g} shift spread={max(ranges):.9g} "
                f"worst={worst[:4]}",
                flush=True,
            )
    if opt.out:
        import json

        with open(opt.out, "w") as target:
            json.dump(rows, target)


if __name__ == "__main__":
    main()
