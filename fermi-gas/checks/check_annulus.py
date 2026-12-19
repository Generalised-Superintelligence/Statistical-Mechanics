#!/usr/bin/env python3
"""Fermion variance and entropies for two plane annuli in continuum.

Install NumPy and SciPy, then run with OPENBLAS_NUM_THREADS=1. This check uses
direct radial Hankel spectra and an independent exact-covariogram variance.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from math import acosh, ceil, exp, expm1, log, pi, sinh, sqrt, tanh

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh, svdvals
from scipy.special import hankel1e, j0, j1, jv, roots_legendre, xlogy


@dataclass(frozen=True)
class Annulus:
    inner: float
    outer: float

    @property
    def radius_sum(self):
        return self.inner + self.outer

    @property
    def area(self):
        return pi * (self.outer - self.inner) * self.radius_sum


NAMES = ("variance", "von Neumann", "Rényi 2")
SLOPES_1D = np.array([pi**-2, 1 / 3, 1 / 4])
PRIMARY = (Annulus(0.41, 1.12), Annulus(0.31, 1.24))
THINNER = (Annulus(0.76, 1.05), Annulus(0.68, 1.17))


def interval_offsets():
    def shannon(x):
        if x < 0.02:
            return (-expm1(-2 * x) / 3 - (2 / 15) * x * x + (2 / 63) * x**4) / x
        return ((x / tanh(x) - 1) / sinh(x) ** 2 - exp(-2 * x) / 3) / x

    def renyi_two(x):
        if x < 0.02:
            term_two = -3 * (17 * 4 + 7) / (360 * 8)
            term_four = 3 * (129 * 16 + 80 * 4 + 31) / (15120 * 32)
            return (-expm1(-2 * x) / 4 + term_two * x * x + term_four * x**4) / x
        return (-2 / sinh(x) ** 2 + 1 / (sinh(x) * sinh(x / 2)) - exp(-2 * x) / 4) / x

    return np.array(
        [
            (1 + np.euler_gamma) / pi**2,
            quad(shannon, 0, 45, points=[0.02], epsabs=1e-11)[0],
            quad(renyi_two, 0, 45, points=[0.02], epsabs=1e-11)[0],
        ]
    )


def annular_log_deficit(annulus):
    """Independent scalar overlap formula for the renormalized translation deficit."""
    a, b = annulus.inner, annulus.outer
    low, high = b - a, b + a

    def cross_loss(t):
        return sqrt(max(0.0, (high - t) * (high + t) * (t - low) * (t + low))) / t**2

    cross = quad(cross_loss, low, high, epsrel=1e-12, epsabs=1e-12)[0]
    return 2 * b * log(4 * b) + 2 * a * log(4 * a) - 2 * cross


def annular_chord_deficit(annulus):
    """Compute the same finite part by integrating one- and two-interval sections."""
    a, b = annulus.inner, annulus.outer

    def inner(y):
        u, v = sqrt((a - y) * (a + y)), sqrt((b - y) * (b + y))
        length = (b * b - a * a) / (v + u)
        return 2 * (1 + log(length)) + log(4 * u * v / (u + v) ** 2)

    def outer(y):
        return 1 + log(2 * sqrt((b - y) * (b + y)))

    first = quad(inner, 0, a, epsabs=1e-11, epsrel=1e-11)[0]
    second = quad(outer, a, b, epsabs=1e-11, epsrel=1e-11)[0]
    return 2 * (first + second)


def coefficients(position, momentum):
    finite_position = annular_log_deficit(position)
    finite_momentum = annular_log_deficit(momentum)
    assert abs(finite_position - annular_chord_deficit(position)) < 3.0e-10
    assert abs(finite_momentum - annular_chord_deficit(momentum)) < 3.0e-10
    surface = position.radius_sum * momentum.radius_sum
    geometry = (
        surface * (log(2) - 3)
        + (momentum.radius_sum * finite_position + position.radius_sum * finite_momentum) / 2
    )
    return SLOPES_1D * surface, interval_offsets() * surface + SLOPES_1D * geometry


@lru_cache(maxsize=512)
def gaussian_rule(order):
    return roots_legendre(order)


def interval_rule(left, right, order):
    nodes, weights = gaussian_rule(order)
    return (left + right) / 2 + nodes * (right - left) / 2, weights * (right - left) / 2


def forbidden_rate(order, radius):
    return order * acosh(order / radius) - sqrt((order - radius) * (order + radius))


def mode_cutoff(radius, accuracy):
    order = ceil(radius) + 1
    while forbidden_rate(order, radius) < accuracy:
        order += 1
    return order


def radial_start(order, outer_frequency, accuracy):
    if not order:
        return 0.0
    left, right = 0.0, float(order)
    for _ in range(45):
        trial = (left + right) / 2
        if forbidden_rate(order, trial) > accuracy:
            left = trial
        else:
            right = trial
    return left / outer_frequency


def disk_radial_kernel(order, radii, weights, bandwidth):
    """Lommel integral of J_m(kr) J_m(ks) k dk over [0,bandwidth]."""
    scaled = bandwidth * radii
    jm, jp = jv(order, scaled), jv(order + 1, scaled)
    root_weight = bandwidth * np.sqrt(radii * weights)
    left = jm * root_weight
    right = scaled * jp * root_weight
    matrix = np.outer(right, left) - np.outer(left, right)
    difference = (scaled[:, None] - scaled[None, :]) * (scaled[:, None] + scaled[None, :])
    np.fill_diagonal(difference, 1)
    matrix /= difference
    diagonal = root_weight**2 * (jm**2 + jp**2 - 2 * order / scaled * jm * jp) / 2
    np.fill_diagonal(matrix, diagonal)
    return matrix


def spectral_sums(values):
    values = np.clip(values, 0, 1)
    variance = values * (1 - values)
    return np.array(
        [
            np.sum(variance),
            -np.sum(xlogy(values, values) + xlogy(1 - values, 1 - values)),
            -np.sum(np.log1p(-2 * variance)),
        ]
    )


def radial_spectra(
    position, momentum, scale, density=0.66, accuracy=27, direct=False, full_spectrum=False
):
    """Diagonalize each angular mode separately, with a paired disk kernel."""
    outer_space = position.outer * scale
    inner_space = position.inner * scale
    modes = mode_cutoff(momentum.outer * outer_space, accuracy)
    result = np.zeros(3)
    particle_count = 0.0
    smallest = 0.0
    largest = 1.0
    points = 0
    for mode in range(modes):
        left = max(inner_space, radial_start(mode, momentum.outer, accuracy))
        nodes = 8 * ceil((density * (outer_space - left) * momentum.outer + 32) / 8)
        radius, weight = interval_rule(left, outer_space, nodes)
        if direct:
            band_nodes = 8 * ceil(
                (density * outer_space * (momentum.outer - momentum.inner) + 32) / 8
            )
            band, frequency_weight = interval_rule(momentum.inner, momentum.outer, band_nodes)
            overlap = jv(mode, np.outer(band, radius))
            overlap *= np.sqrt(band * frequency_weight)[:, None]
            overlap *= np.sqrt(radius * weight)[None, :]
            spectrum = svdvals(overlap, overwrite_a=True, check_finite=False) ** 2
            trace = spectrum.sum()
        else:
            covariance = disk_radial_kernel(mode, radius, weight, momentum.outer)
            covariance -= disk_radial_kernel(mode, radius, weight, momentum.inner)
            trace = np.trace(covariance)
            spectrum = eigvalsh(
                covariance.T,
                overwrite_a=True,
                check_finite=False,
                subset_by_value=None if full_spectrum else (1.0e-14, 1.0 - 1.0e-14),
            )
        if spectrum.size:
            smallest = min(smallest, spectrum.min())
            largest = max(largest, spectrum.max())
        multiplicity = 2 if mode else 1
        result += multiplicity * spectral_sums(spectrum)
        particle_count += multiplicity * trace
        points += nodes
    assert smallest > -3.0e-10 and largest < 1 + 3.0e-10, (smallest, largest)
    return result, particle_count, modes, points


def disk_loss(radius, shift):
    ratio = np.minimum(shift / (2 * radius), 1)
    return 2 * radius**2 * (np.arcsin(ratio) + ratio * np.sqrt(1 - ratio**2))


def annulus_loss(annulus, shift):
    """Area of the annulus minus its translate, stable inside the containment gap."""
    a, b = annulus.inner, annulus.outer
    cross = np.zeros_like(shift)
    outside = shift >= a + b
    cross[outside] = pi * a * a
    middle = (shift > b - a) & ~outside
    t = shift[middle]
    outer_cosine = np.clip((t * t + b * b - a * a) / (2 * t * b), -1, 1)
    inner_cosine = np.clip((t * t + a * a - b * b) / (2 * t * a), -1, 1)
    cross[middle] = (
        a * a * np.arccos(-inner_cosine)
        - b * b * np.arccos(outer_cosine)
        + 0.5 * np.sqrt((a + b - t) * (a + b + t) * (t - (b - a)) * (t + (b - a)))
    )
    return disk_loss(b, shift) + disk_loss(a, shift) - 2 * cross


def cross_tail(a, b, threshold, epsabs):
    """Mixed Bessel tail by Fourier-weighted quadrature of scaled Hankel factors."""

    def envelope(radius, difference):
        first = hankel1e(1, b * radius)
        second = hankel1e(1, a * radius)
        return first * (np.conj(second) if difference else second) / radius

    total = 0.0
    for difference, frequency in [(False, b + a), (True, b - a)]:
        cosine = quad(
            lambda radius: envelope(radius, difference).real,
            threshold,
            np.inf,
            weight="cos",
            wvar=frequency,
            epsabs=epsabs,
            limlst=120,
        )[0]
        sine = quad(
            lambda radius: envelope(radius, difference).imag,
            threshold,
            np.inf,
            weight="sin",
            wvar=frequency,
            epsabs=epsabs,
            limlst=120,
        )[0]
        total += (cosine - sine) / 2
    return total


def overlap_variance_per_length(position, momentum, scale, order=24):
    """Exact covariance-kernel square against the spatial translation deficit."""
    a, b = momentum.inner, momentum.outer
    breaks = scale * np.array(
        sorted(
            set(
                [
                    0.0,
                    position.outer - position.inner,
                    position.outer + position.inner,
                    2 * position.inner,
                    2 * position.outer,
                ]
            )
        )
    )
    nodes, weights = gaussian_rule(order)
    total = 0.0
    for low, high in zip(breaks[:-1], breaks[1:]):
        count = ceil((high - low) * b / pi)
        panel = (high - low) / count
        for start in range(0, count, 2048):
            batches = np.arange(start, min(start + 2048, count))
            radius = low + panel * (batches[:, None] + (1 + nodes) / 2)
            values = b * j1(b * radius) - a * j1(a * radius)
            total += (
                panel
                / 2
                * np.sum(weights * values**2 / radius * annulus_loss(position, radius / scale))
            )
    threshold = breaks[-1]
    tail = (
        b * b * (j0(b * threshold) ** 2 + j1(b * threshold) ** 2)
        + a * a * (j0(a * threshold) ** 2 + j1(a * threshold) ** 2)
    ) / 2
    tail -= 2 * a * b * cross_tail(a, b, threshold, 5.0e-12 / scale)
    return (total + position.area * tail) * scale / (2 * pi)


def ellipse(axis_a, axis_b, angle):
    rotation = np.array([[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]])
    return rotation @ np.diag([axis_a, axis_b])


def directions(count, shift=0.0):
    angle = 2 * pi * (np.arange(count) + shift) / count
    return np.column_stack([np.cos(angle), np.sin(angle)])


def transformed_boundary(annulus, transform, points=1024, shift=0.13):
    radial = directions(points, shift)
    tangent = np.column_stack([-radial[:, 1], radial[:, 0]])
    normals = radial @ np.linalg.inv(transform)
    normals /= np.linalg.norm(normals, axis=1, keepdims=True)
    # The two oriented boundaries have opposite normals. Every angular
    # functional in use is even, so combine their radii in the weights.
    weights = annulus.radius_sum * (2 * pi / points) * np.linalg.norm(tangent @ transform.T, axis=1)
    return normals, weights


def transformed_deficits(annulus, transform, directions_in_physical_space):
    stretch = np.linalg.norm(directions_in_physical_space @ np.linalg.inv(transform).T, axis=1)
    volume_factor = abs(np.linalg.det(transform))
    speed_before_transform = 2 * annulus.radius_sum
    return (
        volume_factor * stretch * speed_before_transform,
        volume_factor
        * stretch
        * (annular_log_deficit(annulus) - speed_before_transform * np.log(stretch)),
    )


def check_elliptical_annuli():
    position, momentum = PRIMARY
    x_transform = ellipse(1.40, 0.76, 0.41)
    k_transform = ellipse(1.27, 0.63, -0.72)
    n_x, weight_x = transformed_boundary(position, x_transform)
    n_k, weight_k = transformed_boundary(momentum, k_transform, shift=0.37)
    speed_x, finite_x = transformed_deficits(position, x_transform, n_k)
    speed_k, finite_k = transformed_deficits(momentum, k_transform, n_x)
    area_x = 2 * (weight_k @ speed_x)
    area_k = 2 * (weight_x @ speed_k)
    assert abs(area_x - area_k) < 3.0e-10
    dot = np.abs(n_x @ n_k.T)
    log_angle = weight_x @ xlogy(dot, dot) @ weight_k
    log_coefficient = SLOPES_1D[0] * area_x / (8 * pi)
    constant = (
        SLOPES_1D[0] * (2 * (weight_k @ finite_x + weight_x @ finite_k) + log_angle)
        + (interval_offsets()[0] - 2 * SLOPES_1D[0]) * area_x
    ) / (8 * pi)
    affine_product = abs(np.linalg.det(x_transform) * np.linalg.det(k_transform))
    stretch = np.linalg.svd(
        np.linalg.inv(x_transform) @ np.linalg.inv(k_transform).T, compute_uv=False
    )
    print(
        f"Noncoaxial elliptical annuli, variance slope {log_coefficient:.10f}, area {constant:.10f}"
    )
    for scale in [32, 128, 512, 2048, 8192]:
        factors = np.linalg.norm(directions(48) * stretch, axis=1)
        variance = affine_product * np.mean(
            [
                factor * overlap_variance_per_length(position, momentum, scale / factor)
                for factor in factors
            ]
        )
        error = variance - log_coefficient * log(scale) - constant
        print(f"  L={scale:5d} variance/L {variance:.10f}, area residual {error:+.3e}", flush=True)
    assert abs(error) < 1.0e-6


def run(args):
    position, momentum = PRIMARY
    slope, constant = coefficients(position, momentum)
    print("Primary spatial and momentum annuli:", position, momentum, flush=True)
    print("                       ", " ".join(f"{name:>14s}" for name in NAMES))
    print("Log slopes              ", " ".join(f"{value:14.9f}" for value in slope))
    print("Predicted area constants", " ".join(f"{value:14.9f}" for value in constant))
    scale = 24
    direct, trace_direct, _, _ = radial_spectra(position, momentum, scale, 0.82, 31, direct=True)
    kernel, trace_kernel, _, _ = radial_spectra(position, momentum, scale, full_spectrum=True)
    dual, trace_dual, _, _ = radial_spectra(momentum, position, scale, full_spectrum=True)
    assert max(abs(trace_kernel - trace_direct), abs(trace_kernel - trace_dual)) < 2.0e-8
    np.testing.assert_allclose(kernel, direct, rtol=0, atol=3.0e-8)
    np.testing.assert_allclose(kernel, dual, rtol=0, atol=3.0e-8)
    print(
        "Direct radial Fourier SVD / kernel, at L=24:",
        " ".join(f"{x:+.2e}" for x in direct - kernel),
    )
    print(
        "Dual radial spectra / kernel, at L=24:      ",
        " ".join(f"{x:+.2e}" for x in dual - kernel),
        flush=True,
    )
    print("L       area-constant residuals for each spectral test")
    for scale in args.scales:
        observed, trace, modes, points = radial_spectra(position, momentum, scale, args.density)
        reference = overlap_variance_per_length(position, momentum, scale)
        error = observed / scale - slope * log(scale) - constant
        trace_reference = position.area * momentum.area * scale**2 / (2 * pi) ** 2
        print(
            f"{scale:4d}   "
            + " ".join(f"{value:+.8e}" for value in error)
            + f"   variance cross-check {observed[0]/scale-reference:+.2e}"
            f"   trace {trace-trace_reference:+.2e}   ({modes} modes, {points} nodes)",
            flush=True,
        )
        assert abs(observed[0] / scale - reference) < 9.0e-9
        assert abs(trace - trace_reference) < 9.0e-6
    if scale >= 256:
        assert np.max(np.abs(error)) < 0.009
    if not args.quick:
        refined, _, _, _ = radial_spectra(
            position, momentum, scale, args.density + 0.13, 34, full_spectrum=True
        )
        np.testing.assert_allclose(refined / scale, observed / scale, rtol=0, atol=4.0e-8)
        print(
            "Refined spectral change/L",
            " ".join(f"{x:+.2e}" for x in (refined - observed) / scale),
            flush=True,
        )

    for label, shapes in [("Primary", PRIMARY), ("Thinner", THINNER)]:
        position, momentum = shapes
        slope, constant = coefficients(position, momentum)
        print(f"{label} large-L variance only, slope {slope[0]:.10f}, area {constant[0]:.10f}")
        for scale in [512, 4096, 16384, 65536]:
            measured = overlap_variance_per_length(position, momentum, scale)
            dual_measured = overlap_variance_per_length(momentum, position, scale)
            assert abs(measured - dual_measured) < 1.5e-8
            discrepancy = measured - slope[0] * log(scale) - constant[0]
            print(
                f"  L={scale:6d} variance/L {measured:.11f}, "
                f"area residual {discrepancy:+.3e}, dual {measured-dual_measured:+.2e}",
                flush=True,
            )
        assert abs(discrepancy) < 1.0e-6
    check_elliptical_annuli()
    print("All double-annulus checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scales", type=int, nargs="+", default=[16, 32, 64, 128, 256, 512])
    parser.add_argument("--density", type=float, default=0.66)
    parser.add_argument(
        "--quick", action="store_true", help="skip largest-scale spectral refinement"
    )
    run(parser.parse_args())
