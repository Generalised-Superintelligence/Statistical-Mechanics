"""Thermal disk and annulus without parameter fitting.

The spectral calculation uses partial waves of the scalar Fourier multiplier.
The integral prediction uses lengths and gaps of straight spatial sections.
The exterior trace for Renyi order 2 uses the exact determinant identity,
not the proposed large-size formula or a discretization of a very large box.
"""

import argparse
from math import ceil, exp, expm1, log, log1p, pi, sqrt
import numpy as np
from scipy.special import jv, expit
from scipy.linalg import eigvalsh, lu_factor, svdvals
from scipy.integrate import quad_vec
from check_annulus import (
    Annulus,
    SLOPES_1D,
    interval_offsets,
    interval_rule,
    spectral_sums,
    radial_start,
    disk_radial_kernel,
    annular_chord_deficit,
    mode_cutoff,
)

DISK = Annulus(0.0, 1.0)
ANNULUS = Annulus(0.49, 1.08)


def logsinhc(u):
    if u <= 0.025:
        v = u * u
        return v * (1 / 6 + v * (-1 / 180 + v * (1 / 2835 - v / 37800)))
    return u + log(-expm1(-2 * u)) - log(2 * u)


def correction(region, tau):
    """The full thermal response, split into isolated intervals and interactions."""
    a, b = region.inner, region.outer
    lam = pi * tau

    def section(y):
        v = sqrt((b - y) * (b + y))
        if y >= a:
            return np.array([logsinhc(lam * 2 * v), 0.0])
        u = sqrt((a - y) * (a + y))
        pair = logsinhc(lam * 2 * v) + logsinhc(lam * 2 * u) - 2 * logsinhc(lam * (u + v))
        return np.array([2 * logsinhc(lam * (v - u)), pair])

    return quad_vec(section, 0.0, b, points=[a], epsabs=2e-11, epsrel=2e-11)[0]


def zero_term(region, L):
    total = region.radius_sum
    T = annular_chord_deficit(region) if region.inner else 2 * log(4)
    geometry = total * (log(L) + log(2) - 3 + log(4)) + T / 2
    return SLOPES_1D * geometry + total * interval_offsets()


def thermal_bulk(region, L, tau):
    if tau == 0:
        return np.zeros(3)
    # epsilon(k)=|k|^2/2, mu=1/2, d=2, integrate x=(energy-mu)/T.
    whole = pi**2 * SLOPES_1D
    cutoff = L / (2 * tau)
    missing = np.zeros(3)
    if cutoff < 45:
        missing = quad_vec(
            lambda x: spectral_sums(np.array([expit(-x)])), cutoff, 60.0, epsabs=1e-13, epsrel=1e-12
        )[0]
    return region.area * tau / (2 * pi) * (whole - missing)


def thermal_nodes(L, tau, R, quality):
    T = tau / L
    kmax = sqrt(1 + 2 * T * (37 + quality * 5))
    # split at fixed values of (energy-mu)/T, then integrate in k
    steps = np.array([-42.0, -24.0, -12.0, -6.0, -3.0, 0.0, 3.0, 6.0, 12.0, 24.0, 42.0])
    breaks = [0.0, *[sqrt(1 + 2 * T * x) for x in steps if 0.0 < 1 + 2 * T * x < kmax * kmax], kmax]
    pieces = []
    for a, b in zip(breaks, breaks[1:]):
        n = ceil((0.68 + 0.10 * quality) * R * (b - a)) + 18 + quality * 6
        pieces.append(interval_rule(a, b, n))
    k, weights = (np.concatenate(values) for values in zip(*pieces))
    f = expit((1 - k * k) / (2 * T))
    return k, weights * k, f, kmax


def spectra(region, L, tau, quality=0, exterior=True):
    R = L * region.outer
    z = -1 + 1j
    if tau == 0:
        kmax = 1.0
    else:
        k, wk, f, kmax = thermal_nodes(L, tau, R, quality)
        complement = (-z * f / (1 + z * f)) * wk
    accuracy = 26 + quality * 6
    modes = mode_cutoff(R * kmax, accuracy)
    output = np.zeros(3)
    count, mutual2 = 0.0, 0.0
    for m in range(modes):
        left = max(region.inner * L, radial_start(m, kmax, accuracy))
        n = ceil((0.66 + 0.13 * quality) * (R - left) * kmax) + 26 + quality * 8
        r, wr = interval_rule(left, R, n)
        if tau == 0:
            B = disk_radial_kernel(m, r, wr, 1.0)
        else:
            H = jv(m, np.outer(r, k)) * np.sqrt(wr * r)[:, None]
            B = (H * (wk * f)) @ H.T
        ev = eigvalsh(B, check_finite=False, overwrite_a=True)
        assert ev[0] >= -1e-9 and ev[-1] <= 1.0 + 1e-9, (ev[0], ev[-1])
        factor = 1 if m == 0 else 2
        count += ev.sum() * factor
        local = spectral_sums(ev)
        output += factor * local
        if tau and exterior:
            D = (H * complement) @ H.T
            D.flat[:: n + 1] += 1
            factorization = lu_factor(D, check_finite=True)[0]
            logdet = np.sum(np.log(np.abs(np.diag(factorization))))
            if m == 0 or m == modes // 2:
                singular = svdvals(D)
                assert singular[-1] > 0.70 and singular[0] < 1.42
                assert abs(np.log(singular).sum() - logdet) < 1e-10
            assert np.isfinite(logdet)
            mutual2 += factor * (local[-1] / 2 - logdet)
    if tau == 0:
        mutual2 = output[-1]
    expected = (L**2 * region.area / (2 * pi)) * (
        0.5 + (tau / L) * log1p(exp(-0.5 * L / tau)) if tau else 0.5
    )
    assert abs(count - expected) < 3e-7, (count, expected)
    return np.r_[output, mutual2] / L


def run(region, sizes, temps, quality=0, refine=True):
    print("\nRegion", region, "Fermi radius 1, dispersion k^2/2, chemical potential 1/2")
    print("First three columns are variance, von Neumann and Renyi 2. Last is half H2.")
    print("Zero row gives normalized spectrum and error against the absolute asymptotic.")
    zero = {}
    for L in sizes:
        direct = spectra(region, L, 0.0, quality)
        zero[L] = direct
        ref = zero_term(region, L)
        print(f"Zero L={L:3d}", direct[:3], "error", direct[:3] - ref)
    for tau in temps:
        part = correction(region, tau)
        asym = SLOPES_1D * part.sum()
        leading_bulk = region.area * pi * tau / 2 * SLOPES_1D
        predicted = np.r_[asym, asym[-1] - leading_bulk[-1]]
        print(f"\nLT={tau}  single-chord part, cross part for S1", part / 3)
        print("Predicted change with linear bulk", predicted)
        for L in sizes:
            actual = spectra(region, L, tau, quality)
            delta = actual - zero[L]
            bulk = thermal_bulk(region, L, tau)
            pred = predicted.copy()
            pred[:3] += bulk - leading_bulk
            print(
                f"L={L:3d} delta",
                delta,
                "residual",
                delta - pred,
                "half H2 - excess",
                actual[-1] - actual[2] + bulk[-1],
                flush=True,
            )
        if refine:
            refined = spectra(region, L, tau, quality + 1)
            print(f"Refined minus first, L={L}", refined - actual, flush=True)
            assert max(abs(refined - actual)) < 5e-8


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sizes", nargs="+", type=int, default=[16, 32, 64, 128, 256])
    parser.add_argument("--temps", nargs="+", type=float, default=[0.08, 0.36, 1.6])
    parser.add_argument("--region", choices=("both", "disk", "annulus"), default="both")
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    np.set_printoptions(precision=10)
    for region in (DISK, ANNULUS):
        if (
            args.region == "disk"
            and region != DISK
            or args.region == "annulus"
            and region != ANNULUS
        ):
            continue
        run(region, args.sizes, args.temps, refine=not args.quick)
