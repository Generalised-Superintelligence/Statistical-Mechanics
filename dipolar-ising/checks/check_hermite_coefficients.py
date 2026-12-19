"""Exact checks for the all-h Hermite coefficient lemma, h >= 250."""

from fractions import Fraction as Q
from math import comb, factorial


def power_polynomial(offset, slope, degree):
    return [Q(comb(degree, j)) * offset ** (degree - j) * slope**j for j in range(degree + 1)]


def coefficient_polynomial(m1, beta_capped):
    tolerance = Q(1, 500)
    beta = (Q(1), Q(0)) if beta_capped else (tolerance, Q(4))
    terms = (
        (Q(1), Q(1), Q(1)),
        (Q(-1), Q(1), Q(0)),
        (Q(4), Q(0), Q(1)),
        (Q(-1), tolerance / 3, Q(4, 3)),
        (Q(-1), *beta),
    )
    result = [Q(0)] * 7
    for j, moment in enumerate((m1, Q(".082"), Q(".025")), 1):
        for weight, offset, slope in terms:
            for i, coefficient in enumerate(power_polynomial(offset, slope, 2 * j)):
                result[i] += moment * weight * coefficient
    return result


def bernstein_coefficients(polynomial, lo, hi):
    degree = len(polynomial) - 1
    powers = [Q(0)] * (degree + 1)
    for i, coefficient in enumerate(polynomial):
        for j, recentered in enumerate(power_polynomial(lo, hi - lo, i)):
            powers[j] += coefficient * recentered
    return [
        sum(powers[j] * Q(comb(k, j), comb(degree, j)) for j in range(k + 1))
        for k in range(degree + 1)
    ]


def main():
    # Exact moments with tau=0 follow by expanding (1-u²)*pi*u/(3 sin pi*u).
    pi_lo, pi_hi = Q("3.14159"), Q("3.14160")
    mlo = (
        pi_lo**2 / 18 - Q(1, 3),
        7 * pi_lo**4 / 1080 - pi_hi**2 / 18,
        31 * pi_lo**6 / 45360 - 7 * pi_hi**4 / 1080,
    )
    assert pi_hi**2 / 18 - Q(1, 3) < Q(".215")
    assert 1 / ((1 + Q(1, 2394)) * (1 + Q(1, 1596)) ** 2) > Q(".998")
    assert Q(27, 10) ** 32 > 10**13
    for k, (lower, target) in enumerate(zip(mlo, (Q(".214"), Q(".082"), Q(".025"))), 1):
        degree = 2 * k
        # 4/(2k)! * integral_{16}^infty z^(2k) exp(-2z) dz.
        tail_bound = Q(4, 10**13) * sum(
            Q(16**j, factorial(j) * 2 ** (degree - j + 1)) for j in range(degree + 1)
        )
        assert Q(".998") * (lower - tail_bound) > target

    # For tau<=1/500, split at saturation of the upper beta.
    knot = (1 - Q(1, 500)) / 4
    for first_moment in (Q(".214"), Q(".215")):
        for lo, hi, cap in ((Q(1, 10), knot, False), (knot, Q(1, 2), True)):
            polynomial = coefficient_polynomial(first_moment, cap)
            smallest = min(bernstein_coefficients(polynomial, lo, hi))
            assert smallest > Q(".0165")
            print(
                "moment",
                str(first_moment),
                "beta cap",
                cap,
                "minimum Bernstein coefficient",
                float(smallest),
            )

    # Elementary fourth-order comparison.
    cutoff = Q(2, 9)
    assert (Q(3, 2) ** 4 + Q(9, 2) ** 4) * cutoff**3 <= 4 + 6 * cutoff
    assert (1 + cutoff) ** 4 - 1 >= 1 + Q(1, 2) ** 4
    assert (1 + Q(1, 3)) ** 4 - 1 >= 2
    print("All Hermite coefficient tail checks passed.")


if __name__ == "__main__":
    main()
