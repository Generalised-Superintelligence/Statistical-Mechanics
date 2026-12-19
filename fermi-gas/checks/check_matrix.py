"""Continuum matrix Fermi symbols. Compare a disk with a ring, without fitting."""

import argparse
from math import cos, sin, pi, ceil, log
import numpy as np
from scipy.integrate import quad
from scipy.special import jv
from scipy.linalg import eigvalsh, svdvals
from check_annulus import (
    Annulus,
    annular_log_deficit,
    annular_chord_deficit,
    disk_radial_kernel,
    spectral_sums,
    mode_cutoff,
    radial_start,
    interval_rule,
)

RING = Annulus(0.35, 1.05)
DISK = Annulus(0.0, 1.0)
CUT = 0.58
BANDS = ((0.0, CUT), (CUT, 1.0))


def data(k, side, mixed):
    """Return both occupations and the real orthogonal eigenbasis at k."""
    k = np.atleast_1d(k)
    t = k * k
    if mixed:
        if side == 0:
            a, b, phase = 0.82 - 0.15 * t, 0.07 + 0.11 * t, 0.20 * t
        else:
            a, b, phase = 0.71 - 0.10 * t, 0.17 + 0.06 * t, 0.92 - 0.10 * t
    else:
        a, b, phase = np.ones_like(k), np.zeros_like(k), (0.0 if side == 0 else 0.72) + 0 * t
    c, s = np.cos(phase), np.sin(phase)
    return np.array([a, b]).T, np.array([[c, -s], [s, c]]).transpose(2, 0, 1)


def symbol(k, side, mixed):
    a, U = data(k, side, mixed)
    return (U[0] * a[0]) @ U[0].T


def jump_weight(P, Q, order):
    # Integrate the trace on the matrix segment, not its diagonal entries.
    # Use t = sin^2(theta) and the half-interval reflection to reduce
    # cancellation close to t=1.
    fP, fQ = (spectral_sums(np.linalg.eigvalsh(x)) for x in (P, Q))
    x, w = interval_rule(0.0, pi / 4, order)
    total = np.zeros(3)
    for u, weight in zip(x, w):
        t = sin(u) ** 2
        for A, B, fA, fB in [(P, Q, fP, fQ), (Q, P, fQ, fP)]:
            actual = spectral_sums(np.linalg.eigvalsh((1 - t) * A + t * B))
            total += weight * 2 / (sin(u) * cos(u)) * (actual - fA + t * (fA - fB))
    return total / pi**2


def prediction(mixed):
    left, right = symbol(CUT, 0, mixed), symbol(CUT, 1, mixed)
    edge = symbol(1.0, 1, mixed)
    noncomm = np.linalg.norm(left @ right - right @ left)
    assert noncomm > 0.15
    print("Inner matrix commutator Frobenius norm", noncomm)
    jump = np.zeros(3)
    for radius, P, Q in [(CUT, left, right), (1.0, edge, np.zeros_like(edge))]:
        b = jump_weight(P, Q, 256)
        b2 = jump_weight(P, Q, 128)
        np.testing.assert_allclose(b2, b, atol=3e-8, rtol=0)
        assert abs(b[0] - np.trace((P - Q) @ (P - Q)) / pi**2) < 2e-10
        print(f"Jump at {radius:.2f}", b)
        jump += radius * b
    bulk = np.zeros(3)
    mean = 0.0
    for j, bounds in enumerate(BANDS):
        for i in range(3):
            bulk[i] += (
                quad(lambda k: k * spectral_sums(data(k, j, mixed)[0])[i], *bounds, epsabs=1.0e-12)[
                    0
                ]
                / 2
            )
        mean += quad(lambda k: k * data(k, j, mixed)[0].sum(), *bounds)[0] / 2
    T = annular_log_deficit(RING)
    assert abs(T - annular_chord_deficit(RING)) < 4e-10
    # bulk and mean are per pi units of spatial area
    target = jump * (T - RING.radius_sum * 2 * log(4)) / 2
    return mean, bulk, jump, target


def radial_eigenvalues(region, scale, mixed, accuracy=27, density=0.62, method="eigen"):
    out = np.zeros(3)
    count = 0.0
    low, high = region.inner * scale, region.outer * scale
    cutoff = mode_cutoff(high, accuracy)
    freq = []
    for side, (a, b) in enumerate(BANDS):
        k, wk = interval_rule(a, b, 8 * ceil((density * high * (b - a) + 22) / 8))
        values, U = data(k, side, mixed)
        freq.append((k, wk, values, U))
    smallest, largest = 0.0, 1.0
    for m in range(cutoff):
        start = max(low, radial_start(m, 1.0, accuracy))
        n = 8 * ceil((density * (high - start) + 26) / 8)
        x, wx = interval_rule(start, high, n)
        if method == "closed":
            assert not mixed
            D = disk_radial_kernel(m, x, wx, 1.0)
            D0 = disk_radial_kernel(m, x, wx, CUT)
            A = np.kron(symbol(0.0, 0, False), D0) + np.kron(symbol(1.0, 1, False), D - D0)
            eig = eigvalsh(A, overwrite_a=True, check_finite=False)
        else:
            blocks = []
            for k, wk, values, U in freq:
                H = jv(m, x[:, None] * k[None, :]) * np.sqrt(x * wx)[:, None]
                H *= np.sqrt(k * wk)[None, :]
                # Column for each frequency and occupied spin eigenstate.
                for j in range(2 if mixed else 1):
                    V = U[:, :, j] * np.sqrt(values[:, j])[:, None]
                    blocks.append(np.vstack([H * V[:, a][None, :] for a in (0, 1)]))
            T = np.hstack(blocks)
            if method == "svd":
                eig = svdvals(T, overwrite_a=True, check_finite=False) ** 2
            else:
                A = T @ T.T
                eig = eigvalsh(A.T, overwrite_a=True, check_finite=False)
        smallest, largest = min(eig[0], eig[-1], smallest), max(eig[0], eig[-1], largest)
        factor = 1 if m == 0 else 2
        out += factor * spectral_sums(eig)
        count += factor * eig.sum()
    assert smallest > -1.0e-9 and largest < 1 + 1.0e-9
    return out, count


def run(mixed, sizes):
    print("\n", "Smooth, partially occupied bands" if mixed else "Two noncommuting projections")
    print("Columns: variance, von Neumann, Renyi 2")
    mean, bulk, jump, target = prediction(mixed)
    print("Unit disk bulk", bulk)
    print("Unit disk log coefficient", jump)
    print("Predicted normalized shape difference", target)
    for region in (DISK, RING):
        ev, number = radial_eigenvalues(region, 12, mixed)
        sv, _ = radial_eigenvalues(region, 12, mixed, density=0.78, method="svd")
        print(f"  {region} SVD - eigenvalues at L=12", sv - ev)
        np.testing.assert_allclose(sv, ev, atol=5e-9, rtol=0)
        if not mixed:
            check, _ = radial_eigenvalues(region, 12, mixed, method="closed")
            np.testing.assert_allclose(check, ev, atol=5e-9, rtol=0)
            print("  Analytic Bessel kernel minus sampled transform", check - ev)
    diff, errors = [], []
    for L in sizes:
        result = []
        for region in (DISK, RING):
            actual, n = radial_eigenvalues(region, L, mixed)
            area = region.outer**2 - region.inner**2
            assert abs(n - L**2 * area * mean) < 1.0e-6
            result.append(actual / L - L * area * bulk)
        comp = result[1] - RING.radius_sum * result[0]
        diff.append(comp)
        errors.append(np.max(abs(comp - target)))
        print(f"L={L:4d} shape difference", comp, "residual", comp - target, flush=True)
    refined = []
    for region in (DISK, RING):
        out, _ = radial_eigenvalues(region, L, mixed, density=0.77, accuracy=33)
        refined.append(out / L - L * (region.outer**2 - region.inner**2) * bulk)
    gap = refined[1] - RING.radius_sum * refined[0] - diff[-1]
    print("Refined minus initial at largest size", gap)
    assert max(abs(gap)) < 1e-7
    if L >= 96:
        assert errors[-1] < 0.02 and errors[-1] < errors[0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sizes", nargs="+", type=int, default=[8, 16, 32, 64, 128, 256])
    options = parser.parse_args()
    np.set_printoptions(precision=9)
    for is_mixed in (False, True):
        run(is_mixed, options.sizes)
    print("Both matrix checks passed.")
