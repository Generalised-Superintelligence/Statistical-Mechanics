#!/usr/bin/env python3
"""Rational certificates for the least excitations at the first checker tie."""

from collections.abc import Iterable
from fractions import Fraction
from math import ceil, factorial, floor, isqrt


if not __debug__:
    raise SystemExit("Assertions must be enabled.")

SCALE = 10**28
Interval = tuple[int, int]


def inverse_three_halves(k: int) -> Interval:
    """Enclose SCALE * k**(-3/2) in consecutive integers."""
    lower = isqrt(SCALE**2 // k**3)
    return lower, lower + 1


def interval_sum(terms: Iterable[tuple[int, Interval]]) -> Interval:
    lower = upper = 0
    for coefficient, (lo, hi) in terms:
        if coefficient < 0:
            lo, hi = hi, lo
        lower += coefficient * lo
        upper += coefficient * hi
    return lower, upper


def checker_kernel(n: int, limit: int) -> Interval:
    assert limit % 2 == 0
    terms = [(1, inverse_three_halves(n * n))]
    terms.extend((2 * (-1) ** y, inverse_three_halves(n * n + y * y)) for y in range(1, limit + 1))
    lower, upper = interval_sum(terms)
    return lower - 2 * inverse_three_halves(n * n + (limit + 1) ** 2)[1], upper


def gamma_lower() -> Fraction:
    panels_per_unit = 2000
    step = Fraction(1, panels_per_unit)
    step_lower = sum((-step) ** k / factorial(k) for k in range(20))
    step_upper = step_lower + step**20 / factorial(20)
    lower_step = floor(SCALE * step_lower)
    upper_step = ceil(SCALE * step_upper)

    lower = [SCALE]
    upper = [SCALE]
    for _ in range(128 * panels_per_unit):
        lower.append(lower[-1] * lower_step // SCALE)
        upper.append((upper[-1] * upper_step + SCALE - 1) // SCALE)

    total = 0
    for k in range(panels_per_unit // 2, 8 * panels_per_unit):
        # Four-term alternating lower bound on b', enclosed across this panel.
        derivative_lower = (
            2 * lower[k + 1] - 8 * upper[4 * k] + 18 * lower[9 * (k + 1)] - 32 * upper[16 * k]
        )
        root_lower = isqrt(SCALE**2 * k // panels_per_unit)
        total += root_lower * max(derivative_lower, 0) ** 2

    # gamma = integral sqrt(t) b'(t)^2 dt / (4 sqrt(pi)).
    return Fraction(1000 * total, 4 * 1773 * panels_per_unit * SCALE**3)


def decimal_endpoint(value: Fraction, places: int, upper: bool) -> str:
    scale = 10**places
    scaled = scale * value
    integer = ceil(scaled) if upper else floor(scaled)
    sign = "-" if integer < 0 else ""
    whole, fractional = divmod(abs(integer), scale)
    return f"{sign}{whole}.{fractional:0{places}d}"


def print_interval(label: str, lower: Fraction, upper: Fraction) -> None:
    lo = decimal_endpoint(lower, 11, upper=False)
    hi = decimal_endpoint(upper, 11, upper=True)
    print(f"{label} in [{lo}, {hi}]")


def main() -> None:
    r = Fraction(11, 250)
    pi_lower = Fraction(223, 71)
    pi_upper = Fraction(22, 7)
    assert sum(pi_lower**k / factorial(k) for k in range(12)) > 1 / r
    assert Fraction(17, 10) ** 2 < pi_lower < pi_upper < Fraction(1773, 1000) ** 2
    assert Fraction(42, 10) ** 2 < 18

    cutoff = 32768
    n_max = 12
    kernel = {n: checker_kernel(n, cutoff) for n in range(1, n_max + 1)}
    assert Fraction(kernel[2][0], SCALE) > Fraction(".0062")
    assert Fraction(kernel[3][1], SCALE) < Fraction(".00015")
    tail = ceil(kernel[n_max][1] * r / (1 - r))
    c_lo, c_hi = interval_sum(((1, 0, -1, 0)[n % 4] - (-1) ** n, kernel[n]) for n in kernel)
    c_lo -= 2 * tail
    c_hi += 2 * tail

    v_lo, v_hi = interval_sum(
        ((-1) ** y, inverse_three_halves(y * y)) for y in range(1, cutoff + 1)
    )
    v_lo -= inverse_three_halves((cutoff + 1) ** 2)[1]
    x_lo, x_hi = interval_sum(((-1) ** n, kernel[n]) for n in kernel)
    lambda_lo = v_lo + x_lo - tail + 2 * c_lo
    lambda_hi = v_hi + x_hi + tail + 2 * c_hi
    spin_lo = Fraction(-4 * lambda_hi, SCALE)
    spin_hi = Fraction(-4 * lambda_lo, SCALE)

    root_two_lower = isqrt(2 * SCALE**2)
    a_lo = 4 * spin_lo - 16 + Fraction(16 * c_lo + 2 * root_two_lower, SCALE)
    a_hi = 4 * spin_hi - 16 + Fraction(16 * c_hi + 2 * (root_two_lower + 1), SCALE)

    line_one_lower = Fraction(4 * (kernel[2][0] - kernel[3][1]), SCALE)
    line_two_lower = 4 * Fraction(kernel[3][0], SCALE) * (1 - 2 * r / (1 - r**4))
    line_two_upper = 4 * Fraction(kernel[3][1], SCALE) / (1 - r**2)
    small_t_upper = Fraction(32, 7) / (Fraction(17, 10) * 18**3 * Fraction(42, 10))
    gamma = gamma_lower()
    gap = Fraction(3, 10000)

    assert Fraction(1352, 1000) < a_lo < a_hi < Fraction(1353, 1000)
    assert gamma > Fraction(57, 1000)
    assert 24 * gamma - a_hi > gap
    assert Fraction(24, 1000) < line_one_lower
    assert Fraction(45, 100000) < line_two_lower < line_two_upper < Fraction(7, 10000)
    assert small_t_upper < Fraction(11, 100000)
    assert line_two_lower - small_t_upper > gap
    assert line_one_lower - 4 * line_two_upper - small_t_upper > gap

    print_interval("c1", Fraction(c_lo, SCALE), Fraction(c_hi, SCALE))
    print_interval("S", spin_lo, spin_hi)
    print_interval("A", a_lo, a_hi)
    print_interval("L(2)", line_two_lower, line_two_upper)
    print(f"gamma > {decimal_endpoint(gamma, 11, upper=False)}")
    print(f"small-t integral < {decimal_endpoint(small_t_upper, 11, upper=True)}")
    print("Every other excitation costs more than A + 0.0003.")
    print("All rational-enclosure assertions passed.")


if __name__ == "__main__":
    main()
