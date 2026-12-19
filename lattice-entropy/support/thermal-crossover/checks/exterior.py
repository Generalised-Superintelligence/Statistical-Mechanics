"""Independent exterior calculation in a finite periodic box, enlarged once.

No Schur transformation is used to compute either entropy. For positive
temperature use the exact Fourier Gram matrices of the region and of its
complement, with exponentially small thermal occupation beyond the truncation.
At zero temperature use independent Gauss quadrature on the continuum line.
"""

import argparse
from math import pi, log, ceil
import numpy as np
from scipy.linalg import eigvalsh, svdvals
from scipy.special import expit
from check_annulus import spectral_sums, SLOPES_1D, interval_offsets, interval_rule
from crossover import logsinhc

SPATIAL = np.array([[-0.93, -0.37], [-0.23, 0.12], [0.61, 1.13]])
FERMI = np.array([[-1.50, -0.64], [0.15, 1.15]])
ROOTS = FERMI.ravel()
V = np.array([abs(np.prod(np.delete(k - ROOTS, j)) / 3) for j, k in enumerate(ROOTS)])
VOL = np.sum(SPATIAL[:, 1] - SPATIAL[:, 0])
TESTS = np.r_[SLOPES_1D, (1.0 + 1 / 0.75) / 6]


def entropy(ev):
    ev = np.clip(ev, 0.0, 1.0)
    # Discard sub-roundoff singular values for this extra noninteger order.
    iv = ev[(ev > 2e-14) & (ev < 1 - 2e-14)]
    return np.r_[spectral_sums(ev), 4 * np.sum(np.log(iv**0.75 + (1 - iv) ** 0.75))]


def edge_sums(intervals, fun):
    v = 0.0
    for j, (a, b) in enumerate(intervals):
        v += fun(b - a)
        for c, d in intervals[j + 1 :]:
            v += fun(d - a) + fun(c - b) - fun(c - a) - fun(d - b)
    return v


def prediction(tau):
    signal = 0.0
    for v in V:
        signal += edge_sums(SPATIAL, lambda x: logsinhc(pi * tau * x / v)) / 2
    return TESTS * signal, TESTS * (signal - VOL * pi * tau / 2 * np.sum(1.0 / V))


def energy(k):
    return np.prod(k[:, None] - ROOTS, axis=1) / 3


def zero_line(L):
    def rule(intervals, scale, osc):
        data = [
            interval_rule(a * scale, b * scale, ceil((b - a) * scale * osc * 0.65) + 24)
            for a, b in intervals
        ]
        return [np.concatenate(items) for items in zip(*data)]

    x, wx = rule(SPATIAL, L, 1.5)
    k, wk = rule(FERMI, 1.0, L * 1.13)
    F = np.exp(1j * np.outer(x, k)) * np.sqrt(np.outer(wx, wk) / (2 * pi))
    vals = svdvals(F) ** 2
    n, m = len(SPATIAL), len(FERMI)
    predicted = interval_offsets() * n * m + SLOPES_1D * (
        n * m * log(L) + m * edge_sums(SPATIAL, log) + n * edge_sums(FERMI, log)
    )
    return entropy(vals), predicted


def gram(f, first_col):
    from scipy.linalg import toeplitz

    root = np.sqrt(f)
    A = toeplitz(first_col)
    A *= root[None, :]
    A *= root[:, None]
    return np.asfortranarray(A)


def separate(L, tau, R, check_w):
    T = tau / L
    # Include all points down to exp(-55) occupation and a spare mode.
    j = np.arange(-ceil(4 * R * L / (2 * pi)), ceil(4 * R * L / (2 * pi)) + 1)
    x = energy(2 * pi * j / (R * L)) / T
    used = np.where(x < 55.0)[0]
    assert used[0] > 1 and used[-1] < len(x) - 2
    s = slice(used[0] - 1, used[-1] + 2)
    x = x[s]
    f = expit(-x)
    n = len(f)
    frequencies = np.arange(n)
    col = sum(
        (b - a)
        / R
        * np.sinc((b - a) * frequencies / R)
        * np.exp(-1j * pi * (a + b) * frequencies / R)
        for a, b in SPATIAL
    )

    def spectrum(a, c):
        ev = eigvalsh(gram(a, c), overwrite_a=True, check_finite=False)
        assert ev[0] > -1.0e-10 and ev[-1] < 1.0 + 1.0e-10
        return ev

    inside = spectrum(f, col)
    outside_col = -col
    outside_col[0] += 1
    outside = spectrum(f, outside_col)
    assert abs(inside.sum() + outside.sum() - f.sum()) < 2.0e-8
    if check_w:
        for w in (-3.0, 0.85, 3.4):
            z = np.expm1(w)
            y = np.expm1(-w)
            shifted = spectrum(expit(w - x), col)
            difference = (
                np.sum(np.log1p(z * outside))
                - np.sum(np.log1p(z * f))
                - np.sum(np.log1p(y * shifted))
            )
            assert abs(difference) < 2.0e-8, (w, difference)
    s_a, s_b, s_full = [entropy(a) for a in (inside, outside, f)]
    return s_a, 0.5 * (s_a + s_b - s_full), s_a - s_full * (VOL / R), n


def run(sizes, tau, ratios):
    pred, hp = prediction(tau)
    print("Speeds", V, "LT", tau)
    print("Entries in each vector are variance, von Neumann, Renyi 2 and Renyi 3/4.")
    print("Predicted local change         ", pred)
    print("Predicted half two-sided change", hp)
    for L in sizes:
        baseline, absolute = zero_line(L)
        print(
            f"L={L} continuum zero spectrum",
            baseline,
            "first 3 minus absolute asymptotic",
            baseline[:3] - absolute,
        )
        prev = None
        for R in ratios:
            local, half, excess, n = separate(L, tau, R, L == sizes[0])
            both = np.r_[local, half, excess]
            print(f"R={R} modes={n} local residual", local - baseline - pred)
            print(" half two-sided change", half - baseline, "residual", half - baseline - hp)
            print(" half minus excess", half - excess)
            if prev is not None:
                print(" largest change on increasing R", np.max(abs(prev - both)))
                assert max(abs(prev - both)) < 5.0e-5
            prev = both


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sizes", type=int, nargs="+", default=[32, 64, 128, 256])
    parser.add_argument("--ratios", type=int, nargs="+", default=[20, 26])
    parser.add_argument("--tau", type=float, default=0.70)
    args = parser.parse_args()
    np.set_printoptions(precision=8)
    run(args.sizes, args.tau, args.ratios)
