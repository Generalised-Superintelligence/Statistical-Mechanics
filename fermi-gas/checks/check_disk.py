#!/usr/bin/env python3
"""Continuum disk entropies by radial Bessel eigenvalues and a variance integral."""

import argparse
from functools import lru_cache
from math import acosh, ceil, exp, expm1, log, pi, sinh, sqrt, tanh

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh, svdvals
from scipy.special import j0, j1, jv, roots_legendre, xlogy


NAMES = ("variance", "von Neumann", "Rényi 2")
SLOPES = np.array([1 / pi**2, 1 / 3, 1 / 4])
GEOMETRY_CONSTANT = 5 * log(2) - 3


def entropy_offsets():
    def integrand_one(x):
        if x < 0.02:
            return (-expm1(-2 * x) / 3 - (2 / 15) * x**2 + (2 / 63) * x**4) / x
        return ((x / tanh(x) - 1) / sinh(x) ** 2 - exp(-2 * x) / 3) / x

    def integrand_two(x):
        if x < 0.02:
            t2 = -3 * (17 * 4 + 7) / (360 * 8)
            t4 = 3 * (129 * 16 + 80 * 4 + 31) / (15120 * 32)
            return (-expm1(-2 * x) / 4 + t2 * x**2 + t4 * x**4) / x
        return (-2 / sinh(x) ** 2 + 1 / (sinh(x) * sinh(x / 2)) - exp(-2 * x) / 4) / x

    c1 = quad(integrand_one, 0, 45, points=[0.02], epsabs=1e-10, epsrel=1e-10)[0]
    c2 = quad(integrand_two, 0, 45, points=[0.02], epsabs=1e-10, epsrel=1e-10)[0]
    assert abs(c1 - 0.495017908) < 2e-9
    return np.array([(1 + np.euler_gamma) / pi**2, c1, c2])


@lru_cache(maxsize=512)
def gaussian_rule(order):
    return roots_legendre(order)


def rule(low, high, order):
    abscissae, weights = gaussian_rule(order)
    return low + (abscissae + 1) * (high - low) / 2, weights * (high - low) / 2


def forbidden_rate(order, radius):
    return order * acosh(order / radius) - sqrt((order - radius) * (order + radius))


def cutoff(radius, rate_cut):
    order = ceil(radius) + 1
    while forbidden_rate(order, radius) < rate_cut:
        order += 1
    return order


def radial_start(order, rate_cut):
    if not order:
        return 0.0
    # For kr < r < m, |J_m(kr)| <= exp[-forbidden_rate(m,r)] by contour shift.
    # Start below the turning point with a generous absolute error margin.
    low, high = 0.0, float(order)
    for _ in range(45):
        middle = (low + high) / 2
        if forbidden_rate(order, middle) > rate_cut:
            low = middle
        else:
            high = middle
    return low


def spectral_sums(values):
    t = np.clip(values, 0, 1)
    var = t * (1 - t)
    return np.array(
        [np.sum(var), -np.sum(xlogy(t, t) + xlogy(1 - t, 1 - t)), -np.sum(np.log1p(-2 * var))]
    )


def radial_matrix(order, radii, weights):
    """Lommel integral for the square of the truncated Hankel transform."""
    jm, jp = jv(order, radii), jv(order + 1, radii)
    rad_weight = np.sqrt(radii * weights)
    x = rad_weight * jm
    y = rad_weight * radii * jp
    numerator = np.outer(y, x) - np.outer(x, y)
    # Factored difference avoids cancellation for neighboring radial nodes.
    difference = (radii[:, None] - radii[None, :]) * (radii[:, None] + radii[None, :])
    np.fill_diagonal(difference, 1)
    numerator /= difference
    diagonal = rad_weight**2 * (jm**2 + jp**2 - 2 * order / radii * jm * jp) / 2
    np.fill_diagonal(numerator, diagonal)
    return numerator, diagonal


def disk_radial(radius, density, rate_cut, direct_svd=False, full_spectrum=False):
    max_order = cutoff(radius, rate_cut)
    observed = np.zeros(len(NAMES))
    occupied = 0.0
    count_points = 0
    smallest, largest = 0.0, 1.0
    for order in range(max_order):
        start = radial_start(order, rate_cut)
        n = 8 * ceil((density * (radius - start) + 30) / 8)
        radii, weights = rule(start, radius, n)
        count_points += n
        if direct_svd:
            freqs, frequency_weights = rule(0, 1, n)
            bessel = jv(order, np.outer(freqs, radii))
            bessel *= np.sqrt(freqs * frequency_weights)[:, None] * np.sqrt(radii * weights)
            values = np.square(svdvals(bessel, overwrite_a=True, check_finite=False))
            trace = np.sum(values)
        else:
            matrix, diagonal = radial_matrix(order, radii, weights)
            trace = np.sum(diagonal)
            if full_spectrum:
                values = eigvalsh(matrix.T, overwrite_a=True, check_finite=False, driver="evr")
            else:
                values = eigvalsh(
                    matrix.T,
                    overwrite_a=True,
                    check_finite=False,
                    driver="evr",
                    subset_by_value=(1e-14, 1 - 1e-14),
                )
        if len(values):
            smallest = min(smallest, values.min())
            largest = max(largest, values.max())
        degeneracy = 2 if order else 1
        occupied += degeneracy * trace
        observed += degeneracy * spectral_sums(values)
    assert smallest > -2e-11 and largest < 1 + 2e-11
    return observed, occupied, max_order, count_points


def overlap_variance(radius, order=18):
    # Relative-displacement integral with exact Bessel-square tail.
    intervals = ceil(2 * radius / pi)
    abscissae, weights = gaussian_rule(order)
    radial_step = 2 * radius / intervals
    points = radial_step * (np.arange(intervals)[:, None] + (1 + abscissae) / 2)
    ratio = points / (2 * radius)
    cutoff_weight = np.arcsin(ratio) / ratio + np.sqrt(1 - ratio**2)
    compact = radial_step / (4 * pi) * np.sum(j1(points) ** 2 * cutoff_weight * weights)
    tail = radius * (j0(2 * radius) ** 2 + j1(2 * radius) ** 2) / 4
    return compact + tail


def print_row(label, radius, observed):
    remainder = observed / radius - SLOPES * log(radius)
    print(f"{label:>12s} L={radius:>8g} c_eff", " ".join(f"{term:13.9f}" for term in remainder))
    return remainder


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radii", nargs="+", type=int, default=[16, 30, 60, 120, 240, 480, 800])
    parser.add_argument("--density", type=float, default=0.62)
    parser.add_argument("--rate-cut", type=float, default=27)
    parser.add_argument(
        "--quick", action="store_true", help="skip the high-radius quadrature refinement"
    )
    args = parser.parse_args()
    offsets = entropy_offsets()
    predicted = offsets + SLOPES * GEOMETRY_CONSTANT
    print("                           ", " ".join(f"{label:>13s}" for label in NAMES))
    print("1D offsets                 ", " ".join(f"{term:13.9f}" for term in offsets))
    print("Area prediction            ", " ".join(f"{term:13.9f}" for term in predicted))
    radius = 24
    direct, trace, _, _ = disk_radial(radius, 0.82, 29, direct_svd=True)
    square, trace_square, _, _ = disk_radial(radius, 0.62, 27, full_spectrum=True)
    print(
        "Hankel SVD minus closed radial kernel at L=24",
        " ".join(f"{term:+.2e}" for term in direct - square),
    )
    np.testing.assert_allclose(direct, square, rtol=0, atol=2e-9)
    assert abs(trace - trace_square) < 1e-9
    for radius in args.radii:
        observed, trace, max_order, points = disk_radial(radius, args.density, args.rate_cut)
        effective = print_row("radial", radius, observed)
        var_reference = overlap_variance(radius)
        var_difference = observed[0] / radius - var_reference
        trace_difference = trace - radius**2 / 4
        print(
            f"{max_order:5d} modes, {points:7d} radial nodes, "
            f"variance/L cross-check {var_difference:+.2e}, particle count {trace_difference:+.2e}",
            flush=True,
        )
        assert abs(var_difference) < 2e-9
        assert abs(trace_difference) < 5e-6
    radius = args.radii[-1]
    if not args.quick:
        refined, _, _, _ = disk_radial(
            radius, args.density + 0.13, args.rate_cut + 7, full_spectrum=True
        )
        print_row("refined", radius, refined)
        print(
            "Radial refinement change / L",
            " ".join(f"{term:+.2e}" for term in (refined - observed) / radius),
        )
        np.testing.assert_allclose(refined / radius, observed / radius, rtol=0, atol=2e-8)
    if radius >= 240:
        assert np.max(np.abs(effective - predicted)) < 0.01
    for radius in (2000, 12000, 100000):
        c_variance = overlap_variance(radius) - SLOPES[0] * log(radius)
        difference = overlap_variance(radius, 24) - overlap_variance(radius)
        print(
            f"overlap only L={radius:>8d} variance c_eff={c_variance:.11f} quadrature change={difference:+.2e}"
        )
    print("All radial, variance, and quadrature checks passed.")


if __name__ == "__main__":
    main()
