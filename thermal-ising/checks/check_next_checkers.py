"""Check the constants for the plaquette theorem at all checkerboard ties h >= 2.

Run python3 run_checks.py --only check_next_checkers from the repository root.
"""

from fractions import Fraction
from math import ceil, factorial, floor, isqrt

from check_first_checker import (
    SCALE,
    checker_kernel,
    decimal_endpoint,
    gamma_lower,
    interval_sum,
    inverse_three_halves,
    print_interval,
)


def cross_coefficient_lower() -> Fraction:
    """Check eta = integral sqrt(t) b'(t)c_2(t) dt / (2 sqrt(pi))."""
    mesh = 1000
    step = Fraction(1, mesh)
    base_lower = sum((-step) ** n / factorial(n) for n in range(20))
    base_upper = base_lower + step**20 / factorial(20)
    lower_step = floor(SCALE * base_lower)
    upper_step = ceil(SCALE * base_upper)
    lower = [SCALE]
    upper = [SCALE]
    for _ in range(80 * mesh):
        lower.append(lower[-1] * lower_step // SCALE)
        upper.append((upper[-1] * upper_step + SCALE - 1) // SCALE)

    total = 0
    for k in range(mesh // 2, 5 * mesh):
        b_prime = 2 * lower[k + 1] - 8 * upper[4 * k] + 18 * lower[9 * (k + 1)] - 32 * upper[16 * k]
        second_coefficient = 4 * lower[4 * (k + 1)] - 24 * upper[9 * k]
        root_t = isqrt(SCALE**2 * k // mesh)
        total += root_t * max(0, b_prime) * max(0, second_coefficient)

    return Fraction(1000 * total, 2 * 1773 * mesh * SCALE**3)


def triangular_distance(n: int, width: int) -> int:
    period = 2 * width
    return min(n % period, (-n) % period)


def main() -> None:
    cutoff = 32768
    limit = 12
    r = Fraction(11, 250)
    pi_lower = Fraction(223, 71)
    pi_upper = Fraction(22, 7)
    assert sum(pi_lower**k / factorial(k) for k in range(12)) > 1 / r
    assert Fraction(17, 10) ** 2 < pi_lower < pi_upper < Fraction(1773, 1000) ** 2
    assert Fraction(42, 10) ** 2 < 18

    kernel = {n: checker_kernel(n, cutoff) for n in range(1, limit + 1)}
    kernel_tail = ceil(kernel[limit][1] * r / (1 - r))
    first_moment_tail = ceil(kernel[limit][1] * r * (limit + 1 - limit * r) / (1 - r) ** 2)
    v_lo, v_hi = interval_sum(
        ((-1) ** n, inverse_three_halves(n * n)) for n in range(1, cutoff + 1)
    )
    v_lo -= inverse_three_halves((cutoff + 1) ** 2)[1]

    j_star_lo, j_star_hi = interval_sum((n, kernel[n]) for n in kernel)
    j_star_hi += first_moment_tail
    second_crossing_lo, second_crossing_hi = interval_sum(
        (3 * triangular_distance(n, 2) - 2 * triangular_distance(n, 3), kernel[n]) for n in kernel
    )
    second_crossing_lo -= 6 * kernel_tail
    second_crossing_hi += 6 * kernel_tail
    _, g_scaled_hi = interval_sum((2 * (n - n % 2), kernel[n]) for n in kernel)
    g_hi = Fraction(g_scaled_hi + 2 * first_moment_tail, SCALE)
    exchange_wall_lower = Fraction(4 * (second_crossing_lo - kernel[1][1]), SCALE)

    root_two_lo = isqrt(2 * SCALE**2)
    a_limit_lo = Fraction(-16 * v_hi - 16 * SCALE + 2 * root_two_lo, SCALE)
    a_limit_hi = Fraction(-16 * v_lo - 16 * SCALE + 2 * (root_two_lo + 1), SCALE)

    def wall_cost(width: int) -> tuple[Fraction, Fraction]:
        count = limit // width
        lo, hi = interval_sum(((-1) ** (m - 1), kernel[m * width]) for m in range(1, count + 1))
        remainder = ceil(kernel[count * width][1] * r**width)
        if count % 2:
            lo -= remainder
        else:
            hi += remainder
        return a_limit_lo + Fraction(16 * lo, SCALE), a_limit_hi + Fraction(16 * hi, SCALE)

    gamma = gamma_lower()
    eta = cross_coefficient_lower()
    j_star_upper = Fraction(j_star_hi, SCALE)
    a_two_lo, a_two_hi = wall_cost(2)
    discarded_22 = Fraction(32, 7) / (Fraction(17, 10) * 18**3 * Fraction(42, 10))
    discarded_12 = Fraction(16, 5) / (Fraction(17, 10) * 18**2 * Fraction(42, 10))
    one_column_lower = -8 * Fraction(v_hi, SCALE) - 4 - 4 * j_star_upper - discarded_12
    nonrectangle_lower = 24 * (gamma - g_hi / 4) + 16 * eta

    assert Fraction(125, 100) < a_limit_lo < a_limit_hi < a_two_lo < a_two_hi < Fraction(1353, 1000)
    assert j_star_upper < Fraction(441, 1000)
    assert g_hi < Fraction(26, 1000)
    assert exchange_wall_lower > Fraction(47, 1000)
    assert gamma > Fraction(57, 1000)
    assert eta > Fraction(1, 100)
    assert discarded_22 < Fraction(11, 100000)
    assert discarded_12 < Fraction(14, 10000)
    assert nonrectangle_lower > Fraction(1372, 1000)
    assert one_column_lower > Fraction(144, 100)

    gap = Fraction(46, 1000)
    assert min(nonrectangle_lower, one_column_lower) - a_two_hi > gap
    assert exchange_wall_lower - discarded_22 > gap

    print_interval("J_star", Fraction(j_star_lo, SCALE), j_star_upper)
    print_interval("c2", Fraction(second_crossing_lo, SCALE), Fraction(second_crossing_hi, SCALE))
    print_interval("A_infinity", a_limit_lo, a_limit_hi)
    for width in range(2, 6):
        print_interval(f"A_{width}", *wall_cost(width))
    print(f"gamma > {decimal_endpoint(gamma, 10, upper=False)}")
    print(f"eta > {decimal_endpoint(eta, 10, upper=False)}")
    print(f"g < {decimal_endpoint(g_hi, 10, upper=True)}")
    print(f"nonrectangular cost > {decimal_endpoint(nonrectangle_lower, 10, upper=False)}")
    print(f"width-one cost > {decimal_endpoint(one_column_lower, 10, upper=False)}")
    print("The gap above the least excitation in each fixed phase is > 0.046.")
    print("All rational-enclosure assertions passed.")


if __name__ == "__main__":
    main()
