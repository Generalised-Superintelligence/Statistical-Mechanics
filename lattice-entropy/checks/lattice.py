"""Exact lattice disk correlations in a square at zero and 45 degrees.

The principal correlation matrix is diagonalized directly. Reflection
blocks are used to reduce memory. A full diagonalization checks the
blocks at the smallest scale. No parameter in the prediction is fitted.
"""

import argparse
from math import pi, log, sqrt, sin, cos
from itertools import product
import numpy as np
from scipy.integrate import quad
from scipy.special import j1
from scipy.linalg import eigvalsh
from check_annulus import interval_offsets, SLOPES_1D, spectral_sums

BAND = 1.9


def spatial():
    def fn(theta):
        a, b = cos(theta), sin(theta)
        return a - b - (a + b) * log(a)

    return 8 * quad(fn, 0, pi / 4, epsabs=2e-13, epsrel=2e-13)[0]


def torus(primitive_length, R=BAND):
    assert R * primitive_length < pi
    u = primitive_length

    def fn(t):
        half = R * cos(t)
        return 2 * half * (1 + log(2 * u * sin(half / u)))

    return quad(fn, 0, pi / 2, epsabs=5e-12, epsrel=5e-12)[0]


def prediction(primitive_length):
    R = BAND
    b = SLOPES_1D
    c = interval_offsets()
    slope = 2 * R / pi * b
    base = b / (4 * pi) * (R * spatial() + 4 * torus(primitive_length)) + 2 * R / pi * (
        c + b * (log(2) - 3)
    )
    return slope, base


def corr_table(maximum, R=BAND):
    length = np.sqrt(np.arange(2 * int(maximum + 1) ** 2 + 1))
    length[0] = 1.0
    entries = R * j1(R * length) / (2 * pi * length)
    entries[0] = R**2 / (4 * pi)
    return entries


def block(X, Y, entries):
    d = X[:, 0, None] - Y[None, :, 0]
    v = X[:, 1, None] - Y[None, :, 1]
    return entries[(d * d + v * v) // 4]


def square(n, turn, center):
    # Work in doubled integer coordinates.
    L = sqrt(2) * n if turn else 2 * n
    side = np.arange(-2 * n + center, 2 * n + 1, 2)
    X = np.stack(np.meshgrid(side, side), axis=-1).reshape(-1, 2)
    keep = np.abs(X).sum(axis=1) if turn else np.max(np.abs(X), axis=1)
    return X[keep < 2 * n], L


def direct(n, turn, center):
    X, L = square(n, turn, center)
    table = corr_table(2 * n)
    A = block(X, X, table)
    assert np.allclose(A, A.T)
    return spectral_sums(eigvalsh(A, check_finite=False)), len(X)


def folded(n, turn, center):
    X, L = square(n, turn, center)
    table = corr_table(2 * n)
    quadrant = X[np.min(X, axis=1) >= 0]
    count = 0
    total = np.zeros(3)
    trace = 0.0
    for a, b in product((-1, 1), repeat=2):
        Y = quadrant[(quadrant[:, 0] >= (a < 0)) & (quadrant[:, 1] >= (b < 0))]
        weights = np.sqrt(np.where(Y[:, 0] == 0, 1.0, 2.0) * np.where(Y[:, 1] == 0, 1.0, 2.0))
        A = np.zeros((len(Y), len(Y)))
        for r, s in product((-1, 1), repeat=2):
            A += (a if r < 0 else 1) * (b if s < 0 else 1) * block(Y, Y * [r, s], table)
        A *= (weights / 2)[:, None] * (weights / 2)[None, :]
        assert np.max(abs(A - A.T)) < 1e-12
        count += len(Y)
        ev = eigvalsh(A.T, check_finite=False, overwrite_a=True)
        assert ev[0] > -1.0e-10 and ev[-1] < 1 + 1.0e-10
        total += spectral_sums(ev)
        trace += ev.sum()
    assert count == len(X) and abs(trace - count * BAND**2 / (4 * pi)) < 1e-7
    return total, L, count


def run(sizes, center):
    labels = ("axes", "diagonal")
    print("Origin offset in both coordinates", center / 2)
    print("Vector entries are variance, von Neumann and Renyi 2")
    for turn in (False, True):
        u = sqrt(2) if turn else 1.0
        slope, area = prediction(u)
        print(
            "\n", labels[int(turn)], "torus finite part", torus(u), "position integral", spatial()
        )
        print("Slope", slope, "predicted constant", area)
        for n in sizes:
            total, L, count = folded(n, turn, center)
            if n == sizes[0] and n <= 16:
                ref, refcount = direct(n, turn, center)
                assert count == refcount and np.max(abs(total - ref)) < 2e-8
                print("Folded minus direct", total - ref)
            residual = total / L - slope * log(L)
            # Also record the same lattice sample indexed by a side length
            # halfway between the last included and first excluded planes.
            mid = (n - 0.5) * sqrt(2) if turn else (2 * n if center else 2 * n - 1)
            centered = total / mid - slope * log(mid)
            print(
                f"n={n:3d} L={L:9.4f} sites={count:5d}",
                residual,
                "error",
                residual - area,
                flush=True,
            )
            print(f"   half-plane L={mid:9.4f}", centered, "error", centered - area, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sizes", type=int, nargs="+", default=[6, 10, 16, 24, 32, 40, 48, 56])
    parser.add_argument("--offset", type=int, choices=[0, 1], default=1)
    opt = parser.parse_args()
    np.set_printoptions(precision=10)
    run(opt.sizes, opt.offset)
