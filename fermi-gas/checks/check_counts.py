"""Fixed cumulants and centered log generating functions for a disk pair."""

import math
import numpy as np
from scipy.linalg import eigvalsh
import mpmath as mp
from check_disk import cutoff, radial_start, rule, radial_matrix, GEOMETRY_CONSTANT

TESTS = (1.2, -0.8, 0.6 + 1.4j, 1.5j)


def offset(v):
    # The principal logarithm of the pair agrees with analytic continuation
    # for the four modest test parameters used below.
    with mp.workdps(36):
        z = 1j * v / (2 * mp.pi)
        a = v**2 / (2 * mp.pi**2)
        return complex(a * GEOMETRY_CONSTANT + 2 * mp.log(mp.barnesg(1 + z) * mp.barnesg(1 - z)))


def count(radius, density):
    cumulant = np.zeros(2)
    centered = np.zeros(len(TESTS), complex)
    for m in range(cutoff(radius, 30)):
        left = radial_start(m, 30)
        n = 8 * math.ceil((density * (radius - left) + 30) / 8)
        x, w = rule(left, radius, n)
        matrix, _ = radial_matrix(m, x, w)
        p = eigvalsh(matrix.T, overwrite_a=True, check_finite=False)
        assert min(p) > -1e-10 and max(p) < 1 + 1e-10
        p = np.clip(p, 0, 1)
        weight = (2 if m else 1) / radius
        q = p * (1 - p)
        cumulant += weight * np.array([(q * (1 - 2 * p)).sum(), (q * (1 - 6 * q)).sum()])
        for i, v in enumerate(TESTS):
            centered[i] += weight * (np.log1p(np.expm1(v) * p) - v * p).sum()
    a = np.square(TESTS) / (2 * math.pi**2)
    return cumulant, centered - a * math.log(radius)


def main():
    theory = np.array([0.0, -3 * float(mp.zeta(3)) / (2 * math.pi**4)])
    target = np.array([offset(v) for v in TESTS])
    print("Predicted K3/L, K4/L", *theory)
    for v, value in zip(TESTS, target):
        print(f"v={v!s:12} predicted centered constant {value:.12g}")
    for size in [32, 64, 128, 256, 512]:
        k, g = count(size, 0.62)
        print(
            f"L={size:4d} K3/L={k[0]:+.9f} K4/L={k[1]:+.9f} |CGF residuals|",
            " ".join(f"{e:.4g}" for e in abs(g - target)),
        )
    kr, gr = count(size, 0.76)
    change = np.max(np.abs(np.r_[k - kr, g - gr]))
    print(f"Max normalized change on refinement at L={size} {change:.3g}")
    assert change < 5e-8
    assert np.max(abs(k - theory)) < 0.01
    assert np.max(abs(g - target)) < 0.01
    print("Count checks passed.")


if __name__ == "__main__":
    main()
