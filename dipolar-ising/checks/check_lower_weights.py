"""Exact moments for both leg splits at p > 2. See the long-range extension."""

from fractions import Fraction as Q
from math import comb, factorial

assert __debug__


def moments():
    # At tau=0: N1 = log(2)/3 - 1/12,
    # Nr = [eta(2r-1)-eta(2r-3)]/(3r) for r>=2.
    log2_upper = Q(347, 500)
    assert sum(log2_upper**k / factorial(k) for k in range(8)) > 2
    eta3_lower = sum(Q((-1) ** (k - 1), k**3) for k in range(1, 11))
    eta5_upper = 1 - Q(1, 32) + Q(1, 243)
    assert log2_upper / 3 - Q(1, 12) == Q(".148")
    N2_lower = (eta3_lower - log2_upper) / 6
    N3_upper = (eta5_upper - eta3_lower) / 9
    # W_tau >= (1-2*tau^2)(1-tau^2*z^2/6) W0.
    # Multiply by z^3/24 and integrate.
    low = Q(47, 49) * (N2_lower - Q(5, 49) * N3_upper)
    assert low > Q(".032")
    print("N1(0) upper:", float(log2_upper / 3 - Q(1, 12)))
    print("N2(1/7) lower:", float(low))


def fourth_order():
    cut = Q(1, 4)
    assert (2**4 + 4**4) * cut**3 < 4 + 6 * cut
    assert (1 + cut) ** 4 - 1 > 1 + Q(2, 3) ** 4
    assert Q(4, 3) ** 4 - 1 > 2


def power_bernstein(lo, hi, degree):
    return [
        sum(
            Q(comb(i, j) * comb(degree, j), comb(4, j)) * lo ** (degree - j) * (hi - lo) ** j
            for j in range(min(i, degree) + 1)
        )
        for i in range(5)
    ]


def lower_polynomial(lo, hi):
    tau0 = Q(1, 65)
    pieces = []
    for degree in (2, 4):
        terms = (
            power_bernstein(1 + lo, 1 + hi, degree),
            power_bernstein(lo, hi, degree),
            power_bernstein((10 * lo + 5 * tau0) / 7, (10 * hi + 5 * tau0) / 7, degree),
            power_bernstein(min(1, 10 * lo / 3 + tau0), min(1, 10 * hi / 3 + tau0), degree),
        )
        pieces.append([t - 1 + 4 * x - a - b for t, x, a, b in zip(*terms, strict=True)])
    return [Q(".148") * v + Q(".032") * w for v, w in zip(*pieces, strict=True)]


def full_check():
    vals = []
    for h in range(2, 32):
        t = Q(1, 2 * h + 1)
        for L in range(1, h):
            x = 2 * L * t
            a = (2 * min(h, (3 * L - 1) // 2) + 1) * t
            b = (2 * min(h, 3 * L) + 1) * t

            def coeff(r):
                n = 2 * r
                return (
                    (1 + x) ** n - 1 + 2 * (x + t) ** n + 2 * (x - t) ** n - 2 * t**n - a**n - b**n
                )

            if coeff(1) < 0:
                assert h >= 3
                lower = Q(".148") * coeff(1) + Q(".032") * coeff(2)
                assert lower > 0
                vals.append((lower, h, L))
    print("small widths: least lower moment sum, h, L:", min(vals))
    cut = Q(3, 10) * Q(64, 65)
    for a, b in ((Q(1, 10), cut), (cut, Q(1, 2))):
        bern = lower_polynomial(a, b)
        print("large-width Bernstein coefficients:", list(map(float, bern)))
        assert min(bern) > Q(".002")
    # Extra oscillatory weights for floor((3s+2)/10).
    f = lambda s: (3 * s + 2) // 10
    for s in range(10):
        for t in range(s, s + 10):
            diff = f(t + 1) - f(s)
            assert 10 * diff <= 3 * (t + 1 - s) + 10
            starts = [k for k in range(s, t + 1) if f(k) > f(k - 1) and f(k + 3) == f(k)]
            assert 10 * len(starts) <= t + 1 - s + 10
    print("Oscillatory counts checked.")


if __name__ == "__main__":
    moments()
    fourth_order()
    full_check()
