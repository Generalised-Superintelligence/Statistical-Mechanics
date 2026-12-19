"""Test the cold area term for disconnected cuts and asymmetric lattice bands.

Lengths are in lattice units. Temperatures are reported through tau = L*T.
Angular endpoints determine the exact zero-temperature Fourier coefficients.
At positive temperature a trapezoid sum computes the coefficients and bulk
term. A doubled grid checks those inputs before any diagonalization.
"""

import argparse
import itertools
import json
from concurrent.futures import ProcessPoolExecutor
from math import sin, pi, log, expm1, ceil
from pathlib import Path

import numpy as np
from scipy.fft import ifft, next_fast_len
from scipy.linalg import eigvalsh
from scipy.special import expit, xlogy

CUTS = ((0, 64), (0, 17, 21, 58), (-9, 8, 34, 51, 59, 77), (0, 5, 6, 15, 16, 32, 49, 61))
BANDS = (
    (0.113, 0.581),
    (0.04, 0.31, 0.58, 0.79),
    (0.04, 0.12, 0.159, 0.437, 0.76, 0.92),
    (0.06, 0.20, 0.26, 0.29, 0.48, 0.65, 0.74, 0.87),
)
SHIFTS = ((0, 1), (1, 3), (4, 7))
SLOPES = np.array([pi**-2, 1 / 3, 1 / 4])
# Single-interval constants from fermi-gas/checks/check_annulus.py.
OFFSETS = np.array([(1 + np.euler_gamma) / pi**2, 0.4950179081349892, 0.40404872003715525])


def traces(x):
    a = np.minimum(x, 1 - x)
    assert a.min() >= -1.0e-10
    a = np.maximum(a, 0)
    return np.array(
        [
            np.sum(a * (1 - a)),
            -np.sum(xlogy(a, a) + (1 - a) * np.log1p(-a)),
            -np.sum(np.log1p(-2 * a * (1 - a))),
        ]
    )


def speeds(angles):
    v = np.array(
        [
            (1 + 0.29 * sin(x + 0.9))
            * np.prod([2 * abs(sin((x - y) / 2)) for y in angles if y != x])
            for x in angles
        ]
    )
    return v / v.max(), v.max()


def pairs(points):
    for i, x in enumerate(points):
        for j in range(i + 1, len(points)):
            yield (1 if (j - i) % 2 else -1), points[j] - x


def geometric_term(cut, band, L, tau):
    x, k = np.array(cut) / 64, 2 * pi * np.array(band)
    v, _ = speeds(k)
    p, q = len(x) // 2, len(k) // 2
    torus = sum(sign * log(2 * sin(d / 2)) for sign, d in pairs(k))

    def thermal(rate):
        if rate == 0:
            return sum(sign * log(d) for sign, d in pairs(x))
        return sum(sign * log(-expm1(-rate * d) / rate) for sign, d in pairs(x))

    base = (SLOPES * log(L) + OFFSETS) * p * q + SLOPES * p * torus
    return (
        base + SLOPES * sum(thermal(2 * pi * tau / w) for w in v) / 2,
        base + SLOPES * q * thermal(2 * pi * tau / v.mean()),
    )


def quadrature(n, angles, scale, T, ngrid):
    t = np.arange(ngrid) * 2 * pi / ngrid
    e = (1 + 0.29 * np.sin(t + 0.9)) / scale
    for a in angles:
        e *= 2 * np.sin((t - a) / 2)
    occ = expit(-e / T)
    return ifft(occ)[:n], traces(occ) / ngrid


def kernel(band, L, tau):
    angles = 2 * pi * np.array(band)
    n = 2 * L + 1
    if tau == 0:
        m = np.arange(1, n)
        a = np.zeros(n, dtype=complex)
        for x, y in angles.reshape(-1, 2):
            a[0] += (y - x) / (2 * pi)
            a[1:] += (np.exp(1j * m * y) - np.exp(1j * m * x)) / (2j * pi * m)
        return a, np.zeros(3), 0.0
    T = tau / L
    v, scale = speeds(angles)
    g = next_fast_len(ceil(max(16 * n, 36 * v.max() / T, 4096)))
    a, b = quadrature(n, angles, scale, T, g)
    c, d = quadrature(n, angles, scale, T, 2 * g)
    error = max(np.max(abs(a - c)), np.max(abs(b - d)))
    assert error < 1.0e-10, (L, tau, band, error)
    return c, d, error


def sites(cut, L, shift):
    i, j = shift
    points = []
    for x, y in np.array(cut).reshape(-1, 2):
        lower = (x * L * j - i * 64) // (64 * j) + 1
        upper = (y * L * j - i * 64 - 1) // (64 * j)
        points.extend(range(lower, upper + 1))
    return np.array(points)


def trial(task):
    size, sea, tau = task
    band = BANDS[sea]
    kernel_values, bulk, quad_error = kernel(band, size, tau)
    records = []
    for ic, cut in enumerate(CUTS):
        theory, common_speed = geometric_term(cut, band, size, tau)
        seen = {}
        for ish, shift in enumerate(SHIFTS):
            x = sites(cut, size, shift)
            key = tuple(x - x[0])
            duplicate = key in seen
            if not duplicate:
                diffs = x[:, None] - x[None, :]
                A = kernel_values[abs(diffs)]
                A[diffs < 0] = A[diffs < 0].conj()
                assert A[0, 0].imag == 0.0
                count = len(x) * A[0, 0].real - np.real(np.vdot(A, A))
                del diffs
                ev = eigvalsh(A, overwrite_a=True, check_finite=False)
                raw = traces(ev)
                assert abs(raw[0] - count) < 2.0e-9
                seen[key] = raw - len(x) * bulk
            result = seen[key]
            records.append(
                dict(
                    L=size,
                    band=sea,
                    tau=tau,
                    cut=ic,
                    shift=ish,
                    n=len(x),
                    values=result.tolist(),
                    prediction=theory.tolist(),
                    error=(result - theory).tolist(),
                    reused=duplicate,
                    common_error=(result - common_speed).tolist(),
                    quad=float(quad_error),
                )
            )
    return records


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sizes", nargs="+", type=int, default=[64, 129, 256])
    p.add_argument("--taus", nargs="+", type=float, default=[0.0, 0.125, 0.5, 2.0, 8.0])
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if min(args.taus) < 0 or min(args.sizes) < 16:
        p.error("Use nonnegative temperatures and sizes at least 16.")
    archive = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for L in args.sizes:
            rows = list(
                itertools.chain.from_iterable(
                    pool.map(trial, itertools.product([L], range(len(BANDS)), args.taus))
                )
            )
            archive.extend(rows)
            print(
                "L",
                L,
                "samples",
                len(rows),
                "diagonalizations",
                sum(not x["reused"] for x in rows),
                "grid error",
                max(x["quad"] for x in rows),
            )
            for tau in args.taus:
                sub = [x for x in rows if x["tau"] == tau]
                err = np.abs([x["error"] for x in sub])
                alt = np.abs([x["common_error"] for x in sub])
                print(
                    "tau",
                    tau,
                    "max",
                    err.max(axis=0),
                    "mean",
                    err.mean(axis=0),
                    "one speed",
                    alt.mean(axis=0),
                )
            if args.output:
                args.output.write_text(json.dumps(archive) + "\n")


if __name__ == "__main__":
    main()
