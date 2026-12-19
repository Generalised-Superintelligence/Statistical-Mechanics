"""Finite checks for the mechanism in Section 10 of the lattice paper.

Momentum coordinates are in turns. In a rectangular sample, let U be
a subset of the last row, with complement V within that row. Compare
the average of the traces for U and V with the average for a full and
an empty row. The variance difference before normalization is exactly
the sum of |p_{i-j}|² over i in U and j in V. This calculation tests
the finite identity and the section variance, not the infinite smooth cut.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from math import pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh
from scipy.special import j1, jn_zeros, xlogy
from threadpoolctl import threadpool_limits

SEAS = ("disk", "second-zero", "twins", "band")
RADII = {"disk": 1 / (2 * pi), "second-zero": jn_zeros(1, 1)[0] / (4 * pi), "twins": 0.12}
PATTERNS = ("alternating", "blocks", "words", "random", "step", "one-site")


def coefficient(sea, x, y):
    """Fourier coefficients for an integer displacement (x,y)."""
    if sea == "band":
        return (x == 0) * 0.24 * np.sinc(0.24 * y)
    r = RADII[sea]
    d = np.hypot(x, y)
    val = np.where(d == 0, pi * r * r, r * j1(2 * pi * r * d) / np.where(d == 0, 1, d))
    if sea == "twins":
        # Two disjoint disks centered at (+/-1/4, 0).
        return val * np.array([2.0, 0.0, -2.0, 0.0])[x % 4]
    return val


def sections():
    """Compare quadrature, the exact disk formula and the Fourier sum."""
    k = np.arange(1, 131073)
    for sea in SEAS:
        if sea == "band":
            mean, var = 0.24, 0.0
        else:
            r = RADII[sea]
            copies = 2 if sea == "twins" else 1

            def vertical(x):
                return 2 * sqrt(max(0.0, r * r - x * x))

            mean = copies * quad(vertical, -r, r, epsabs=1e-13, epsrel=1e-13)[0]
            second = copies * quad(lambda x: vertical(x) ** 2, -r, r)[0]
            var = second - mean**2
            assert abs(var - (copies * 16 * r**3 / 3 - (copies * pi * r * r) ** 2)) < 1e-13
        assert abs(coefficient(sea, 0, 0) - mean) < 1e-13
        p = coefficient(sea, k, 0)
        err = abs(2 * np.sum(p * p) - var)
        assert err < 1e-11
        if sea == "twins":
            assert np.all(p[::2] == 0) and abs(p[1]) > 0.01
        if sea == "second-zero":
            assert abs(p[1]) < 1e-15 and abs(p[0]) > 0.01
        if sea == "disk":
            assert abs(var / 5 - (32 - 3 * pi) / (240 * pi**3)) < 1e-14 and var / 5 > 0.003
        print(f"{sea:12s} G = {var/5:.12f}   Parseval error = {err:.3g}")


def words(width):
    return ((np.arange(2**width)[:, None] >> np.arange(width)) & 1).astype(bool)


def reversals():
    """Exhaust small word sizes, then check the loss budget algebraically."""
    count = 0
    for w in range(3, 17):
        rows = words(w)
        u = rows.ravel()
        for k in range(1, (w - 1) // 2 + 1):
            a, b, c = rows[:, : -2 * k], rows[:, k:-k], rows[:, 2 * k :]
            assert np.count_nonzero((a != b) & (b != c)) == (w - 2 * k) * 2 ** (w - 2)
            v = np.pad(u, 2 * k)
            turns = np.count_nonzero((v[: -2 * k] != v[k:-k]) & (v[k:-k] != v[2 * k :]))
            exits = np.count_nonzero(v[:-k] & ~v[k:])
            double = np.count_nonzero(v[: -2 * k] & ~v[2 * k :])
            assert turns == 2 * exits - double
            count += 1
    for n in range(1, 257):
        w = 32 * n
        length = w * 2**w
        hits = 30 * n * 2 ** (w - 2)
        assert 64 * hits == 15 * length
        assert 5 * (hits - 3 * (length // 96)) >= length
    print(f"{count} exhaustive word and spacing pairs, 256 integer loss budgets")


def traces(c, mask):
    p = eigvalsh(c[np.ix_(mask, mask)], check_finite=False)
    assert p[0] > -1e-11 and p[-1] < 1 + 1e-11
    p = np.clip(p, 0, 1)
    q = 1 - p
    v = p * q
    return np.array(
        [
            v.sum(),
            -np.sum(xlogy(p, p) + xlogy(q, q)),
            -np.log1p(-2 * v).sum(),
            -np.log(p**6 + q**6).sum() / 5,
        ]
    )


def mask_for(name, n):
    x = np.arange(n)
    if name == "alternating":
        return x % 2 == 0
    if name == "blocks":
        return x % 4 < 2
    if name == "words":
        return words(4).ravel()[:n]
    if name == "random":
        return np.random.default_rng(101 + n).random(n) < 0.5
    if name == "step":
        return x < n // 2
    assert name == "one-site"
    return x == n // 2


@threadpool_limits.wrap(limits=1)
def trial(args):
    sea, n, depth = args
    y, x = np.indices((depth + 1, n)).reshape(2, -1)
    c = coefficient(sea, x[:, None] - x, y[:, None] - y)
    lower = y < depth
    reference = traces(c, lower) + traces(c, np.ones_like(lower))
    p = coefficient(sea, np.arange(1, n), 0)
    rows = []
    for name in PATTERNS:
        u = mask_for(name, n)
        left = lower | u[x]
        right = lower | ~u[x]
        delta = (traces(c, left) + traces(c, right) - reference) / (2 * n)
        pairs = [np.count_nonzero(u[:-k] != u[k:]) for k in range(1, n)]
        err = abs(delta[0] - np.dot(p * p, pairs) / n)
        assert err < 1e-12, (args, name, err)
        if sea == "band" or (sea == "twins" and name == "alternating"):
            assert max(abs(delta)) < 1e-11, (args, name, delta)
        if sea == "twins" and name == "blocks":
            assert delta[0] > 0.001, (args, name, delta)
        rows.append((sea, n, depth, name, err, *delta))
    return rows


def block_certificate(depth):
    """Enclose the complementary block contrast at order six, width eight.

    For the twin disks, odd horizontal Fourier coefficients vanish. The
    two column parities give identical matrices, each with four columns.
    Use ball arithmetic on one copy, then restore the factor two.
    """
    from flint import arb, arb_mat, ctx

    with ctx.workprec(256):
        radius = arb(3) / 25

        def entry(a, b):
            dx, dy = a[0] - b[0], a[1] - b[1]
            if dx == 0 and dy == 0:
                return 2 * arb.pi() * radius**2
            d = arb(4 * dx * dx + dy * dy).sqrt()
            return (-1) ** dx * 2 * radius * (2 * arb.pi() * radius * d).bessel_j(1) / d

        def det(top):
            sites = list(product(range(4), range(depth))) + [(x, depth) for x in top]
            p = arb_mat([[entry(a, b) for b in sites] for a in sites])
            eye = arb_mat([[int(a == b) for b in sites] for a in sites])
            d = (p**6 + (eye - p) ** 6).det()
            assert d > 0
            return d

        ratio = det([0, 2]) * det([1, 3]) / (det([]) * det(range(4)))
        return -ratio.log() / 40


def compare_signs(data):
    """An order-six trace can have either sign in finite rectangles."""
    for depth in (1, 2):
        enclosure = block_certificate(depth)
        assert enclosure < -0.0016 if depth == 1 else enclosure > 0.0183
        observed = next(row[-1] for row in data if row[:4] == ("twins", 8, depth, "blocks"))
        assert abs(float(enclosure) - observed) < 1e-12
        print(f"Width 8, depth {depth}, twins, blocks, h6: {enclosure.str(23)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    sections()
    reversals()
    cases = list(product(SEAS, [8, 16, 24, 32, 48, 64], [1, 2, 3, 6]))
    with ProcessPoolExecutor(args.jobs) as pool:
        data = [row for group in pool.map(trial, cases) for row in group]
    print(f"{len(data)} complementary pairs, max variance error {max(row[4] for row in data):.3g}")
    compare_signs(data)
    print("Width 64 with six full rows. Differences per site along the last row.")
    print(f"{'Sea':12s} {'Pattern':12s}     variance           h1           h2           h6")
    for sea, n, d, name, err, *values in data:
        if n == 64 and d == 6 and name in ("alternating", "blocks", "words"):
            print(f"{sea:12s} {name:12s} " + " ".join(f"{v:12.6g}" for v in values))


if __name__ == "__main__":
    main()
