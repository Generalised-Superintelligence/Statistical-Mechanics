"""Continuum Nyström check of conditioned and empty-gap entropy interactions."""

from math import pi

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh
from scipy.special import j1, roots_legendre, xlogy


ORDERS = (0.5, 1.0, 2.0)
GEOMETRIES = {
    "X": (0.0,),
    "XZ": (-0.5, 0.5),
    "XY": (-1.0, 1.0),
    "XZY": (-1.0, 0.0, 1.0),
}


def disk_kernel(dx, dy):
    """Fourier projection kernel of the angular-frequency disk of radius one."""
    distance = np.hypot(dx, dy)
    mask = distance > 0
    value = j1(distance)
    np.divide(value, distance, where=mask, out=value)
    value /= 2 * pi
    value[~mask] = 1 / (4 * pi)
    return value


def covariance_spectrum(scale, order, centers):
    """Tensor Gauss–Legendre Nyström matrix in four reflection sectors."""
    assert order % 2 == 0
    points, weights = roots_legendre(order)
    x = scale * np.concatenate([points / 2 + center for center in centers])
    x_weights = scale / 2 * np.tile(weights, len(centers))
    y = scale * points / 2
    y_weights = scale / 2 * weights
    keep_x = x > 0
    keep_y = y > 0
    xx, yy = np.meshgrid(x[keep_x], y[keep_y], indexing="ij")
    point_weights = np.sqrt(x_weights[keep_x, None] * y_weights[None, keep_y]).ravel()
    xx, yy = xx.ravel(), yy.ravel()
    size = len(xx)
    matrix = np.empty((size, size), order="F")
    spectra = []
    for parity_x in (1, -1):
        for parity_y in (1, -1):
            # Build one sector at a time. Row panels keep all Bessel
            # temporaries small, and the LAPACK input is Fortran contiguous.
            for begin in range(0, size, 96):
                rows = slice(begin, begin + 96)
                dx, sx = xx[rows, None] - xx, xx[rows, None] + xx
                dy, sy = yy[rows, None] - yy, yy[rows, None] + yy
                panel = disk_kernel(dx, dy)
                panel += parity_x * disk_kernel(sx, dy)
                panel += parity_y * disk_kernel(dx, sy)
                panel += parity_x * parity_y * disk_kernel(sx, sy)
                panel *= point_weights[rows, None]
                panel *= point_weights
                matrix[rows, :] = panel
            spectra.append(eigvalsh(matrix, overwrite_a=True, check_finite=False, driver="evr"))
    result = np.concatenate(spectra)
    assert len(result) == order**2 * len(centers)
    mean = scale**2 * len(centers) / (4 * pi)
    np.testing.assert_allclose(result.sum(), mean, rtol=2e-14)
    overshoot = max(0.0, -result.min(), result.max() - 1)
    return np.clip(result, 0, 1), overshoot


def observables(spectrum):
    reflected = np.minimum(spectrum, 1 - spectrum)
    phi = np.log1p(-reflected)
    return np.array(
        [
            (
                np.log1p(reflected**alpha + np.expm1(alpha * phi)).sum() / (1 - alpha)
                if alpha != 1.0
                else (-xlogy(reflected, reflected) - (1 - reflected) * phi).sum()
            )
            for alpha in ORDERS
        ]
        + [np.sum(spectrum * (1 - spectrum))]
    )


def interaction(scale, order):
    values, excursions = {}, {}
    for name, centers in GEOMETRIES.items():
        spectrum, excursions[name] = covariance_spectrum(scale, order, centers)
        values[name] = observables(spectrum)
    empty = values["XY"] - 2 * values["X"]
    filled = values["XZY"] + values["X"] - 2 * values["XZ"]
    return empty / scale, filled / scale, max(excursions.values())


def check_reflection_sectors():
    scale, order, centers = 6, 8, GEOMETRIES["XZY"]
    points, weights = roots_legendre(order)
    x = np.concatenate([scale * (points / 2 + center) for center in centers])
    y = scale * points / 2
    xx, yy = (a.ravel() for a in np.meshgrid(x, y, indexing="ij"))
    root_weights = scale / 2 * np.sqrt(np.tile(weights, len(centers))[:, None] * weights).ravel()
    matrix = disk_kernel(xx[:, None] - xx, yy[:, None] - yy)
    matrix *= root_weights[:, None]
    matrix *= root_weights
    expected = eigvalsh(matrix)
    actual, _ = covariance_spectrum(scale, order, centers)
    np.testing.assert_allclose(np.sort(actual), expected, atol=2e-15, rtol=1e-13)


def prediction():
    def integral(r):
        triangle = 1 - abs(r - 2)
        # Stable evaluation of sqrt(r**2+1)-r.
        return 2 * triangle / (r * r * (np.hypot(r, 1) + r))

    ray = quad(integral, 1, 2, epsabs=1e-13)[0] + quad(integral, 2, 3, epsabs=1e-13)[0]
    coefficients = [(1 + 1 / order) / 6 for order in ORDERS] + [1 / pi**2]
    return -ray * np.array(coefficients) / (2 * pi)


def quadrature_order(scale):
    return 2 * int(np.ceil((0.64 * scale + 14) / 2))


def main():
    print("Columns: Renyi 1/2, von Neumann, Renyi 2, number variance", flush=True)
    check_reflection_sectors()
    print("Four reflection sectors agree with full Nyström spectrum.", flush=True)
    target = prediction()
    print("Predicted normalized interaction", target, flush=True)
    errors = []
    for scale in (8, 16, 24, 32, 40, 48, 56, 64):
        order = quadrature_order(scale)
        empty, filled, excursion = interaction(scale, order)
        error = np.max(np.abs(np.stack((empty, filled)) - target))
        errors.append(error)
        print(f"L={scale:2d} q={order:2d}  empty={empty}  filled={filled}", flush=True)
        print(
            f"  max limit error={error:.7g}  max filling change={np.max(abs(filled-empty)):.7g}  spectral excursion={excursion:.3g}",
            flush=True,
        )
        assert excursion < 1e-9
        # Variance is quadratic, so the finite-spectrum mixed term is exactly
        # independent of which sites between the two marks are observed.
        np.testing.assert_allclose(empty[-1], filled[-1], atol=2e-11, rtol=0)
    empty_ref, filled_ref, excursion = interaction(scale, order + 6)
    refinement = np.max(np.abs(np.stack((empty_ref - empty, filled_ref - filled))))
    print(
        f"L={scale} q={order + 6} refinement max change={refinement:.7g}  spectral excursion={excursion:.3g}",
        flush=True,
    )
    assert refinement < 5e-7
    assert errors[-1] < 0.001 and errors[-1] < 0.2 * errors[0]
    print("Passed spectral enclosure, refinement and approach checks.")


if __name__ == "__main__":
    main()
