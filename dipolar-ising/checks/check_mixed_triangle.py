"""Exact rational checks for the mixed-triangle upper bounds."""

from fractions import Fraction as Q


def upper_error(x):
    m = Q(513, 2)
    rounding = (Q(5, 2) * x + 4) * (Q(1, 3) + 1 / m) / (4 * m)
    midpoint = (72 + 16 * (Q(17, 8) * x + 6) + Q(53, 32) * x * x + Q(37, 8) * x + Q(13, 4)) / (
        24 * m * m
    )
    assert midpoint < Q(38, 100000) and midpoint + 3 / (4 * m * m) < Q(4, 10000)
    return rounding + midpoint + 6 * Q(1, 10**100)


def main():
    for x, desired in [(8, Q(83, 10000)), (4, Q(49, 10000)), (0, Q(15, 10000))]:
        result = upper_error(x)
        assert result < desired
        print(f"x={x}: bound {float(result):.12f} < {float(desired):.4f}")
    assert Q(1, 3) + Q(1, 10**100) < Q(335, 1000)
    assert 4 * (8 / Q(99, 100) ** 2 + 1 / Q(99, 100)) < 40
    assert 40 * 257 * Q(1, 100) ** 257 / Q(99, 100) < Q(1, 10**100)


if __name__ == "__main__":
    main()
