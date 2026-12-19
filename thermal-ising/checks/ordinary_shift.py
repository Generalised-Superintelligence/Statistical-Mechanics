"""Rational checks for the defect energies and residual at the first ordinary stripe tie.
No quadrature and no external packages. All decimal comparisons below are rational.
"""

from collections import defaultdict
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

SCALE = 10**25


def multiply(p, q):
    result = defaultdict(int)
    for i, a in p.items():
        for j, b in q.items():
            result[i + j] += a * b
    return {i: c for i, c in result.items() if c}


def add(p, q):
    result = defaultdict(int, p)
    for j, c in q.items():
        result[j] += c
    return dict(result)


def integrate_lower(poly):
    # Integral of 16 sqrt(t/pi) p(exp(-t)) for t >= 0.
    total = 0
    for i, c in poly.items():
        assert i > 0
        v = isqrt(SCALE**2 // i**3)
        assert v * v * i**3 <= SCALE**2 < (v + 1) ** 2 * i**3
        total += c * (v + (c < 0))
    return Q(8 * total, SCALE)


def coefficients():
    # Left. Keep the first squared derivative and one ordered cross term.
    left = []
    for exp, mul, power3 in [(2, 1, 4), (5, 4, 2)]:
        r = {exp: mul}
        for i in [2] + [3] * power3 + [4] * 2 + [5] * 4 + [6] * 2:
            r = multiply(r, {0: 1, i: -1})
        r = multiply(r, {0: 1, 2: -1, 7: -4, 8: -2})
        left.append(integrate_lower(r))
    assert left[0] > Q(".82") and left[1] > Q(".16")
    print("Left coefficient lower bounds:", *(float(v) for v in left))

    # Right. e^{-t}=x. Differentiate the factors of odd index 1,3,5.
    # Keep all even factors up to 12, and bound omitted product deficits.
    even = {0: 1}
    for j in range(2, 13, 2):
        for _ in range(1 if j == 2 else 2):
            even = multiply(even, {0: 1, j: -1})
    even = multiply(even, {0: 1, 2: -1, 14: -4})
    poly = [{}, {}, {}]
    for a in (1, 3, 5):
        block = [multiply(even, {2 * a: 1}), {}, {}]
        for b in (1, 3, 5):
            if b == a:
                continue
            f = {0: 1, 2 * b: -2, 4 * b: 1}
            g = {b: 4, 2 * b: 8, 3 * b: 4}
            block = [
                add(multiply(block[k], f), multiply(block[k - 1], g) if k else {}) for k in range(3)
            ]
        poly = [add(p, q) for p, q in zip(poly, block)]
    right = list(map(integrate_lower, poly))
    print("Right coefficient lower bounds:", *(float(v) for v in right))
    a, b, c = map(Q, ("1.14", ".78", ".34"))
    assert all(v > u for v, u in zip(right, (a, b, c)))
    alpha, target = Q("1.30"), Q(".60")
    assert 4 * c * (a - alpha / 4 - target) > (b - alpha) ** 2
    assert left[0] + left[1] - alpha / 4 > target and left[0] + 3 * alpha / 4 > target


# Inclusive intervals, represented as pairs of exact Fractions.
def interval(c):
    return (c, c)


def times(a, p):
    l, u = p
    return (a * l, a * u) if a >= 0 else (a * u, a * l)


def plus(*args):
    return tuple(sum(x) for x in zip(*args))


def inv(k):
    n = isqrt(SCALE**2 // k**3)
    return Q(n, SCALE), Q(n + 1, SCALE)


def signed_sum(terms):
    lo, hi = 0, 0
    for c, k in terms:
        a = isqrt(SCALE**2 // k**3)
        lo += c * (a + (c < 0))
        hi += c * (a + (c > 0))
    return Q(lo, SCALE), Q(hi, SCALE)


def atan_interval(x):
    t = sum((-1) ** i * x ** (2 * i + 1) / (2 * i + 1) for i in range(18))
    return t, t + x**37 / 37


def constants():
    pi = plus(times(16, atan_interval(Q(1, 5))), times(-4, atan_interval(Q(1, 239))))
    assert Q("3.14159") < pi[0] < pi[1] < Q("3.14160")
    # Both image tails have positive coefficients. e^(-pi) < 1/23.
    cap = 8192
    minus, image = {}, {}
    for n in range(1, 13):

        def line(sign):
            return signed_sum(
                ((1 if y == 0 else 2 * sign**y), n * n + y * y) for y in range(cap + 1)
            )

        minus[n] = plus(line(-1), (-2 * inv(n * n + (cap + 1) ** 2)[1], 0))
        image[n] = plus(line(1), interval(-Q(2, n * n)), (0, Q(1, cap * cap)))
    zeta3 = plus(signed_sum((1, n * n) for n in range(1, cap + 1)), (0, Q(1, 2 * cap * cap)))

    # For all these sums |coefficient(n)| <= 2 n^4, including the constants.
    # n>=13: successive n^4-ratios are <= (14/13)^4 < 2.
    def estimate(seq, coef, ratio):
        first = 2 * 13**4 * ratio * seq[12][1]
        error = first / (1 - 2 * ratio)
        return plus(*[times(coef(n), v) for n, v in seq.items()], (-error, error))

    def a(fn):
        return estimate(minus, fn, Q(1, 23))

    def b(fn):
        # The first few residual sums have a large absolute rounding compared
        # to tiny true values. Use positivity and geometric decay from n=4.
        for n in range(5, 13):
            image[n] = (0, min(image[n][1], image[n - 1][1] / 529))
            assert image[n][1] > 0
        return estimate(image, fn, Q(1, 529))

    cos = (1, 0, -1, 0)
    sin = (0, 1, 0, -1)
    gap = plus(times(3, zeta3), times(-4, a(lambda n: 1)))
    Lp = times(2, a(lambda n: n * n))
    Lpp = times(Q(4, 3), a(lambda n: (-1) ** n * (n**4 - n * n)))
    j = plus((pi[0] ** 2 / 8, pi[1] ** 2 / 8), b(lambda n: cos[n % 4] - (-1) ** n))
    Rp = plus(pi, times(2, b(lambda n: n * sin[n % 4])))
    c = plus(times(2, Rp), times(-4, j))
    alpha = Q("1.30")
    low0 = plus(times(2, j), times(-Q(1, 2), c), times(-1, Lp), interval(-alpha / 4))
    low1 = plus(low0, interval(alpha), times(-1, c), times(Q(1, 2), Lpp))
    assert min(low0[0], low1[0]) > Q(".6")
    for pair, lo, hi in (
        (c, "1.34850", "1.34852"),
        (Lp, ".90725", ".90726"),
        (Lpp, ".08664", ".08666"),
        (gap, "1.8709242", "1.8709244"),
    ):
        assert Q(lo) < pair[0] < pair[1] < Q(hi)
    assert c[0] - alpha / 2 > Q(".69")
    for name, v in [
        ("s1", j),
        ("single", gap),
        ("c", c),
        ("Lprime", Lp),
        ("Lsecond", Lpp),
        ("left at 0", low0),
        ("left at -1", low1),
    ]:
        print(name, *(round(float(u), 10) for u in v))
    assert Q("1.25853") < j[0] < j[1] < Q("1.25855")
    assert Q("1.87092") < gap[0] < gap[1] < Q("1.87093")
    return gap, j


def energy(rows, h, offset, gap, j):
    points = [
        (x, y, (-1) ** ((x + offset) // h))
        for y, row in enumerate(rows)
        for x in range(row.bit_length())
        if row & (1 << x)
    ]
    result = times(len(points), gap)
    for (x, y, s), (a, b, t) in combinations(points, 2):
        k = (x - a) ** 2 + (y - b) ** 2
        coeff = inv(k)
        if k == 1:
            coeff = plus(coeff, times(-1, j))
        result = plus(result, times(4 * s * t, coeff))
    return result


def check_energies(gap, j):
    pair = plus(times(2, gap), times(-4, inv(2)))
    assert Q("2.32763") < pair[0] < pair[1] < Q("2.32764")
    assert Q("2.3276349") < pair[0] < pair[1] < Q("2.3276351")
    assert gap[1] < pair[0] and pair[1] < Q("2.4")
    g, a = gap[0], j[1]
    assert 2 * g + 4 * (1 - a) > Q("2.4")
    assert 2 * g + 12 * (1 - a) > 0
    inc = g + 4 * (1 - a) - 4 * inv(5)[1]
    assert inc > Q(".47") and pair[0] + inc > Q("2.4")
    assert 2 * g + Q(4, 27) + 8 * (1 - a) - Q(48, 27) > 0
    print("Diagonal pair", *(round(float(u), 10) for u in pair))
    for rows, offset in [((3, 4), 0), ((1, 6), 1), ((6, 9, 9, 6), 1)]:
        result = energy(rows, 2, offset, gap, j)
        lower = Q("2.7032" if len(rows) == 4 else "2.8066")
        assert lower < result[0] < result[1] < lower + Q("0.0001")
        print("Other class", rows, *(round(float(u), 10) for u in result))


if __name__ == "__main__":
    coefficients()
    check_energies(*constants())
    print("Rational spectral and individual-energy checks passed.")
