"""Two continuum unit squares, one rotated. The deficit polynomial fixes the constants."""

from math import cos, sin, pi, log, ceil
import numpy as np
from scipy.linalg import eigvalsh
from scipy.special import roots_legendre
from check_disk import entropy_offsets, spectral_sums, SLOPES


def theory(angle):
    # Unit squares have loss V*t - a*b*t^2 until the first component shift
    # reaches one. Afterwards there is no overlap.
    a, b = abs(cos(angle)), abs(sin(angle))
    t = 1 / max(a, b)
    V = a + b
    finite = V * log(t) - a * b * t + 1 / t
    dot_log = sum(x * log(x) for x in (a, b) if x)
    scale = V / pi
    geometric = (2 * finite - 2 * V + dot_log) / pi
    return scale * SLOPES, scale * entropy_offsets() + geometric * SLOPES


def spectrum(L, angle, order):
    # Inversion gives two independent reflection sectors. Each kernel is
    # the product of sinc functions in the two momentum axes.
    c, s = cos(angle), sin(angle)
    x, w = roots_legendre(order)
    assert order % 2 == 0
    xx = L / 2 * np.repeat(x[x > 0], order)
    yy = L / 2 * np.tile(x, order // 2)
    u, v = (c * xx + s * yy) / (2 * pi), (-s * xx + c * yy) / (2 * pi)
    rw = L / (4 * pi) * np.sqrt(w[x > 0, None] * w[None, :]).ravel()
    n = u.size
    result = []
    for sector in (1, -1):
        k = np.empty((n, n), order="F")
        for a in range(0, n, 64):
            chunk = slice(a, a + 64)
            U, V = u[chunk, None], v[chunk, None]
            direct = np.sinc(U - u) * np.sinc(V - v)
            reflected = np.sinc(U + u) * np.sinc(V + v)
            k[chunk] = (direct + sector * reflected) * rw * rw[chunk, None]
        result.append(eigvalsh(k, check_finite=False, overwrite_a=True))
    values = np.hstack(result)
    assert abs(values.sum() - (L / (2 * pi)) ** 2) < 1.0e-9
    assert values.min() >= -1.0e-10 and values.max() < 1 + 1.0e-10
    return spectral_sums(values) / L


def product_check(L, order):
    x, w = roots_legendre(order)
    z, a = x * L / (4 * pi), np.sqrt(w * L / (4 * pi))
    p = eigvalsh(np.sinc(z[:, None] - z) * a[:, None] * a)
    return spectral_sums(np.outer(p, p).ravel()) / L


def main():
    print("Unit squares. Columns are variance, von Neumann entropy and Renyi entropy of order 2.")
    for angle in (0.0, 0.33, pi / 4):
        slope, constant = theory(angle)
        print(f"angle {angle:.9f} slope {slope} constant {constant}")
        errors = []
        for L in (8, 16, 32, 64, 96):
            grid = 2 * ceil((L * (cos(angle) + sin(angle)) * 0.34 + 15) / 2)
            observed = spectrum(L, angle, grid)
            if angle == 0:
                np.testing.assert_allclose(observed, product_check(L, grid), rtol=0, atol=2.0e-9)
            residual = observed - slope * log(L) - constant
            print(f"L={L:3d} n={grid:2d} residual {residual}", flush=True)
            errors.append(np.max(abs(residual)))
        change = np.max(abs(observed - spectrum(L, angle, grid + 6)))
        print(f"max refinement change {change:.3g}", flush=True)
        assert change < 1.0e-7
        assert errors[-1] < errors[0] and errors[-1] < 0.05
    print("Square and product checks passed.")


if __name__ == "__main__":
    main()
