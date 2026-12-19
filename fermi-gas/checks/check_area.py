"""Independent continuum checks for the next fermionic area coefficient.

Use one BLAS thread. Requires NumPy and SciPy. The default checks integrate
the exact variance. The optional --entropy also diagonalizes continuum
Nyström matrices to calculate the von Neumann entropy.
"""

import argparse
from dataclasses import dataclass
from math import ceil, log, pi

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.linalg import eigvalsh, svdvals
from scipy.spatial.distance import cdist
from scipy.special import j0, j1, sici, xlogy


C_VARIANCE = (1 + np.euler_gamma) / pi**2
B_VARIANCE = 1 / pi**2


def ellipse(axis_a, axis_b, angle):
    rotation = np.array([[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]])
    return rotation @ np.diag([axis_a, axis_b])


def directions(count, offset=0.0):
    angle = ((np.arange(count) + offset) / count) * (2 * pi)
    return np.column_stack([np.cos(angle), np.sin(angle)])


def rotate_left(vectors):
    return np.column_stack([-vectors[:, 1], vectors[:, 0]])


@dataclass(frozen=True)
class AreaFactors:
    double_area: float
    log_position_chord: float
    log_momentum_chord: float
    log_angle: float

    def coefficients(self, b_value, interval_constant):
        phase_space = 2 * pi
        leading = b_value * self.double_area / (4 * phase_space)
        constant = (
            b_value * (2 * self.log_position_chord + 2 * self.log_momentum_chord + self.log_angle)
            + interval_constant * self.double_area
        ) / (4 * phase_space)
        return leading, constant


def boundary(shape, count, offset):
    radial = directions(count, offset)
    transverse = rotate_left(radial)
    weights = np.linalg.norm(transverse @ shape.T, axis=1) * (2 * pi / count)
    normals = radial @ np.linalg.inv(shape)
    normals /= np.linalg.norm(normals, axis=1, keepdims=True)
    return normals, weights


def half_width_and_log_chord(shape, ray_direction):
    """Project the ellipse and integrate the log chord across that projection."""
    transverse = rotate_left(ray_direction)
    half_width = np.linalg.norm(transverse @ shape, axis=1)
    inverse_ray = np.linalg.norm(ray_direction @ np.linalg.inv(shape).T, axis=1)
    integrated_log_chord = 2 * half_width * (np.log(4 / inverse_ray) - 1)
    return half_width, integrated_log_chord


def area_factors(position, momentum, count=1536):
    n_x, weights_x = boundary(position, count, 0.127)
    n_k, weights_k = boundary(momentum, count, 0.379)
    width_x, log_chord_x = half_width_and_log_chord(position, n_k)
    width_k, log_chord_k = half_width_and_log_chord(momentum, n_x)
    double_area_x = 4 * (weights_k @ width_x)
    double_area_k = 4 * (weights_x @ width_k)
    assert abs(double_area_x - double_area_k) < 2.0e-9 * double_area_x
    angle = np.abs(n_x @ n_k.T)
    log_angle = weights_x @ xlogy(angle, angle) @ weights_k
    return AreaFactors(
        double_area_x, weights_k @ log_chord_x, weights_x @ log_chord_k, float(log_angle)
    )


def disk_lost_area(distance):
    clipped = np.minimum(distance / 2, 1)
    return 2 * (np.arcsin(clipped) + clipped * np.sqrt(1 - clipped**2))


def exact_variance(position, momentum, scale, angular_points=80):
    """Exact continuum integral with finite radial quadrature and exact Bessel tail."""
    determinant = abs(np.linalg.det(position) * np.linalg.det(momentum))
    inverse_product = np.linalg.inv(position) @ np.linalg.inv(momentum).T
    # The covariogram integral only sees the two singular values of inverse_product.
    singular_values = np.linalg.svd(inverse_product, compute_uv=False)
    stretch = np.linalg.norm(directions(angular_points) * singular_values, axis=1)
    nodes, weights = leggauss(24)
    radial_integrals = []
    for factor in stretch:
        endpoint = 2 * scale / factor
        segments = ceil(endpoint / 2.5)
        panel_width = endpoint / segments
        radius = panel_width * (np.arange(segments)[:, None] + (1 + nodes) / 2)
        summand = j1(radius) ** 2 / radius * disk_lost_area(radius * factor / scale)
        finite = panel_width / 2 * np.sum(summand * weights)
        infinite_tail = pi * (j0(endpoint) ** 2 + j1(endpoint) ** 2) / 2
        radial_integrals.append(finite + infinite_tail)
    return determinant * scale**2 / (2 * pi) * np.mean(radial_integrals)


def constant_shannon():
    def integrand(x):
        if x < 0.025:
            first = 1 / 3 - (2 / 15) * x**2 + (2 / 63) * x**4
        else:
            first = (x / np.tanh(x) - 1) / np.sinh(x) ** 2
        return (first - np.exp(-2 * x) / 3) / x

    return quad(integrand, 0, 35, epsabs=3e-11)[0]


def nystrom(position, momentum, scale, refinement=1.0):
    """Diagonalize the true continuum kernel on a polar quadrature."""
    frequency_radius = scale * np.linalg.norm(momentum.T @ position, ord=2)
    radial_count = ceil(refinement * (0.75 * frequency_radius + 12))
    angular_count = 4 * ceil(refinement * (3 * frequency_radius + 18) / 4)
    nodes, weights = leggauss(radial_count)
    radius = (1 + nodes) / 2
    area_weights = np.repeat(
        (radius * weights / 2) * (2 * pi / angular_count) * abs(np.linalg.det(position)) * scale**2,
        angular_count,
    )
    points = (radius[:, None, None] * directions(angular_count)[None, :, :]).reshape(-1, 2)
    transformed = scale * points @ position.T @ momentum
    kernel = cdist(transformed, transformed)
    # Keep at most three dense arrays in memory and reuse the distance matrix.
    for start in range(0, len(points), 64):
        stop = min(start + 64, len(points))
        distances = kernel[start:stop]
        values = np.full_like(distances, 0.5)
        np.divide(j1(distances), distances, out=values, where=distances != 0)
        distances[:] = values
    square_root_weight = np.sqrt(area_weights)
    kernel *= (abs(np.linalg.det(momentum)) / (2 * pi)) * square_root_weight[:, None]
    kernel *= square_root_weight[None, :]
    eigenvalues = eigvalsh(kernel, overwrite_a=True, check_finite=False)
    assert eigenvalues[0] > -1e-10 and eigenvalues[-1] < 1.0 + 1e-10
    eigenvalues = np.clip(eigenvalues, 0, 1)
    variance = eigenvalues @ (1 - eigenvalues)
    entropy = -np.sum(xlogy(eigenvalues, eigenvalues) + xlogy(1 - eigenvalues, 1 - eigenvalues))
    return entropy, variance, len(points)


def check_ellipses():
    cases = (
        (ellipse(1.35, 0.72, 0.41), ellipse(1.19, 0.78, -0.57)),
        (ellipse(2.0, 0.56, 0.27), ellipse(1.1, 0.60, 1.23)),
    )
    shear = np.array([[1.19, 0.61], [-0.23, 0.76]])
    for index, (position, momentum) in enumerate(cases, 1):
        factors = area_factors(position, momentum)
        leading, constant = factors.coefficients(B_VARIANCE, C_VARIANCE)
        dual = area_factors(momentum, position).coefficients(B_VARIANCE, C_VARIANCE)
        affine = area_factors(shear @ position, np.linalg.inv(shear).T @ momentum)
        assert np.allclose([leading, constant], dual, rtol=0, atol=4e-7)
        assert np.allclose(
            [leading, constant], affine.coefficients(B_VARIANCE, C_VARIANCE), rtol=0, atol=4e-7
        )
        print(f"Ellipse case {index}, variance coefficients {leading:.9f} {constant:.9f}")
        residuals = []
        for scale in [6, 12, 24, 48, 96, 192, 384]:
            variance = exact_variance(position, momentum, scale)
            dual_variance = exact_variance(momentum, position, scale)
            affine_variance = exact_variance(
                shear @ position, np.linalg.inv(shear).T @ momentum, scale
            )
            assert abs(dual_variance - variance) < 1e-9 * scale
            assert abs(affine_variance - variance) < 1e-9 * scale
            residual = variance / scale - leading * log(scale) - constant
            residuals.append(residual)
            print(f"  L={scale:3d}  variance/L={variance/scale:.9f}  error {residual:+.3e}")
        assert abs(residuals[-1]) < max(1.2e-5, abs(residuals[0]) / 4)
    return cases


def check_balls_three_dimensional():
    b_value = B_VARIANCE
    leading = b_value / 2
    constant = b_value * (log(2) + np.euler_gamma / 2 - 0.25)
    print(f"Three-dimensional unit balls, predicted {leading:.9f} log L + {constant:.9f}")
    for scale in [12, 24, 48, 96, 192, 384]:
        endpoint = 2 * scale
        sine, cosine = np.sin(endpoint), np.cos(endpoint)
        first = (np.euler_gamma + log(2 * endpoint) - sici(2 * endpoint)[1]) / 2
        first += (np.sin(2 * endpoint) / endpoint - sine**2 / endpoint**2 - 1) / 2
        # Evaluate spherical j_1^2 using its closed trigonometric formula.
        # The tail identity uses the derivative of
        # -sin(r)^2/(3 r^3) + 2 sin(r) cos(r)/(3 r^2).
        integral_sine_squared_over_r2 = sine**2 / endpoint + pi / 2 - sici(2 * endpoint)[0]
        tail = (1 / endpoint + integral_sine_squared_over_r2) / 3
        tail += sine**2 / (3 * endpoint**3)
        tail -= 2 * sine * cosine / (3 * endpoint**2)
        # A direct quadrature evaluates the r^3-weighted term.
        nodes, weights = leggauss(24)
        panel_width = endpoint / ceil(endpoint / 2)
        radius = panel_width * (np.arange(ceil(endpoint / 2))[:, None] + (1 + nodes) / 2)
        spherical_j = (np.sin(radius) / radius - np.cos(radius)) / radius
        integral_cubic = panel_width / 2 * np.sum(weights * radius**3 * spherical_j**2)
        result = b_value * (first - integral_cubic / (12 * scale**2) + 4 * scale * tail / 3)
        error = result - leading * log(scale) - constant
        print(f"  L={scale:3d} variance/L^2={result:.9f} error {error:+.3e}")
    assert abs(error) < 2.0e-4


def direct_fourier_entropy(position, momentum, scale, radial_count=14, angular_count=44):
    """Independently sample the rectangular restricted Fourier operator."""
    nodes, weights = leggauss(radial_count)
    radius = (1 + nodes) / 2
    angular = directions(angular_count)
    points = (radius[:, None, None] * angular[None, :, :]).reshape(-1, 2)
    normalized_weights = np.repeat(radius * weights * pi / angular_count, angular_count)
    x_points = scale * points @ position.T
    k_points = points @ momentum.T
    phase = x_points @ k_points.T
    transform = np.exp(1j * phase) / (2 * pi)
    transform *= np.sqrt(normalized_weights)[:, None] * np.sqrt(normalized_weights)[None, :]
    transform *= scale * np.sqrt(abs(np.linalg.det(position) * np.linalg.det(momentum)))
    eigenvalues = np.clip(svdvals(transform, overwrite_a=True, check_finite=False) ** 2, 0, 1)
    return -np.sum(xlogy(eigenvalues, eigenvalues) + xlogy(1 - eigenvalues, 1 - eigenvalues))


def check_entropy(case):
    position, momentum = case
    interval_constant = constant_shannon()
    leading, constant = area_factors(position, momentum).coefficients(1 / 3, interval_constant)
    print(f"Von Neumann interval constant {interval_constant:.9f}")
    print(f"Ellipse case 1, entropy coefficients {leading:.9f} {constant:.9f}")
    residuals = []
    for scale in [4, 8, 12, 16]:
        entropy, variance, modes = nystrom(position, momentum, scale)
        exact = exact_variance(position, momentum, scale)
        assert abs(variance - exact) < 1.0e-6
        residual = entropy / scale - leading * log(scale) - constant
        residuals.append(residual)
        if scale == 4:
            direct = direct_fourier_entropy(position, momentum, scale)
            dual_direct = direct_fourier_entropy(momentum, position, scale)
            assert abs(direct - entropy) < 1e-8
            assert abs(dual_direct - direct) < 1e-10
            print(f"  Direct Fourier SVD and Nyström difference {direct-entropy:+.3e}")
        print(
            f"  L={scale:2d} nodes={modes:4d} S/L={entropy/scale:.9f} "
            f"error {residual:+.3e} variance error {variance-exact:+.3e}"
        )
    refined, variance, modes = nystrom(position, momentum, scale, refinement=1.18)
    assert abs(refined - entropy) < 3.0e-6
    print(f"Last quadrature refinement to {modes} nodes changed entropy by {refined-entropy:+.3e}")
    assert abs(residuals[-1]) < max(0.01, abs(residuals[0]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--entropy", action="store_true")
    options = parser.parse_args()
    geometries = check_ellipses()
    check_balls_three_dimensional()
    if options.entropy:
        check_entropy(geometries[0])
