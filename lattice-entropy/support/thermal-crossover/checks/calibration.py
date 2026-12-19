"""Check constants via the two-occupation functional, independent of spectra."""

from math import log, pi
import numpy as np
from scipy.special import expit
from scipy.integrate import quad_vec
from check_annulus import interval_rule, interval_offsets, SLOPES_1D
import mpmath as mp


def constants(n):
    s, ws = interval_rule(0.0, 85.0, n)
    y = expit(-s)
    dm = np.tanh(s / 2)
    densities = np.array(
        [y * (1 - y) * dm, s * y * (1 - y), 2 * (y - expit(-2 * s)), 3 * (expit(-0.75 * s) - y)]
    )
    weighted = 2 * densities * ws

    def phi2(x):
        return weighted @ (np.sinh(s) / (np.cosh(s) + np.cosh(x)))

    def fun(x):
        f = phi2(x) / pi**2
        if min(f) < -1e-15:
            raise ArithmeticError("negative density")
        return np.r_[f, log(2 * pi / x) * f]

    for x in (0.002, 0.2, 3.0, 10.0, 28.0):
        assert abs(phi2(x)[1] - (x / (2 * np.sinh(x / 2))) ** 2) < 1.0e-10
    return quad_vec(fun, 0.0, 85.0, epsabs=1.0e-12, epsrel=1.0e-12, limit=350)[0]


if __name__ == "__main__":
    mp.mp.dps = 40
    np.set_printoptions(precision=13)
    exact = (mp.log(2 * mp.pi) - mp.digamma(3) - mp.zeta(2, derivative=1) / mp.zeta(2)) / 3
    print("von Neumann, analytic finite part", exact)
    result = constants(384)
    ref = constants(256)
    print("Variance, von Neumann, Renyi 2, Renyi 3/4")
    print("Slopes from thermal integral", result[:4])
    print("Constants from thermal integral", result[4:])
    print("Max order refinement error", max(abs(result - ref)))
    print("Prior interval constants by other integrals", interval_offsets())
    np.testing.assert_allclose(result[:4], np.r_[SLOPES_1D, 7 / 18], rtol=0, atol=5e-11)
    np.testing.assert_allclose(result[4:7], interval_offsets(), rtol=0, atol=5e-10)
    assert abs(float(exact) - result[5]) < 1e-11 and max(abs(result - ref)) < 1e-10
