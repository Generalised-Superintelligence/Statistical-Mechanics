"""Rigorous candidate energies for straight runs and rectangles at s2."""

from functools import cache
from itertools import combinations
from flint import arb as B, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from check_first_stripe import estimate, make_line
from check_dipolar import pure_D

ctx.dps = 65
pi = B.pi()
aliases = make_line(2 * pi)
zeta3 = B(3).zeta()


def sign(x, w):
    return 1 - 2 * ((x // w) % 2)


@cache
def D(w):
    return pure_D(w) + estimate(aliases, 2 * pi, lambda n: min(n % (2 * w), 2 * w - n % (2 * w)), w)


@cache
def crossing(h):
    return (h + 1) * D(h) - h * D(h + 1)


@cache
def edge_sum(w):
    return pi * pi / (6 * w * w) + estimate(
        aliases, 2 * pi, lambda n: (-1) ** (n // w + 1) if n % w == 0 else 0, 1
    )


@cache
def single(x, w, h):
    period = 2 * w

    def coefficient(n):
        return sign(x + n, w) + sign(x - n, w)

    axial = (
        2 * sum(B(2).zeta(B(i) / period) * coefficient(i) for i in range(1, period + 1)) / period**2
    )
    axial += estimate(aliases, 2 * pi, coefficient, 2)
    nearest = 2 + coefficient(1)
    return 2 * (crossing(h) * nearest - 2 * zeta3 - axial)


def rectangle(a, b, x, w, h):
    J = crossing(h)
    cost = b * sum(single(x + i, w, h) for i in range(a))
    for i in range(a):
        for j in range(i, a):
            dx = j - i
            orientation = sign(x + i, w) * sign(x + j, w)
            for dy in range(0 if dx else 1, b):
                norm = B(dx * dx + dy * dy)
                phi = 1 / (norm * norm.sqrt()) - J * (norm == 1)
                count = b - dy
                if dx and dy:
                    count *= 2
                cost += 4 * count * orientation * phi
    return cost


def flip_energy(rows, width, origin):
    points = [
        (x + origin, y)
        for y, row in enumerate(rows)
        for x in range(row.bit_length())
        if (row >> x) & 1
    ]
    result = sum(single(x % width, width, 2) for x, _ in points)
    for (x, y), (a, b) in combinations(points, 2):
        squared = B((x - a) ** 2 + (y - b) ** 2)
        coefficient = 1 / (squared * squared.sqrt())
        if squared == 1:
            coefficient -= crossing(2)
        result += 4 * sign(x, width) * sign(a, width) * coefficient
    return result


def verify():
    for h in range(2, 6):
        J = crossing(h)
        for w in (h, h + 1):
            expected = 4 * J - 4 * zeta3 + 4 * edge_sum(w)
            assert (single(0, w, h) - expected).contains(0)
            for x in range(1, w - 1):
                assert single(x, w, h) > expected
    assert crossing(5) > pi * pi / 3 + estimate(aliases, 2 * pi, lambda n: 1, 1)

    increment = lambda w, L: 4 * (edge_sum(w) - B(3).zeta(L + 1))
    assert increment(2, 1) > 0
    assert increment(3, 1) < 0 < increment(3, 2)
    e2 = single(0, 2, 2)
    e3 = single(0, 3, 2) + increment(3, 1)
    assert e3 < e2
    print("s2", crossing(2).str(25))
    print("Width-two singleton", e2.str(25))
    print("Width-three edge singleton", single(0, 3, 2).str(25))
    print("Width-three edge dimer", e3.str(25))

    # Constant-sign rectangles. For L>=1 successive increments increase.
    for w, target, limit, best in [
        (2, e2, B("5.55"), {(1, 1, 0), (1, 1, 1)}),
        (3, e3, B("4.55"), {(1, 2, 0), (1, 2, 2)}),
    ]:
        for a in range(1, w + 1):
            for x in range(w - a + 1):
                for L in range(1, 12):
                    current = rectangle(a, L, x, w, 2)
                    if (a, L, x) in best:
                        assert (current - target).contains(0)
                        assert current < limit
                    else:
                        assert current > limit
                    next_energy = rectangle(a, L + 1, x, w, 2)
                    if next_energy > current:
                        assert next_energy > limit
                        break
                else:
                    raise AssertionError((w, a, x))
    print("All constant-sign rectangles checked at s2.")

    # The remaining width-two changes up to reflection are two opposing
    # two-by-two rectangles. The width-three changes are opposing staggered
    # adjacent columns of lengths L,K>=2, minimized at L=K=2.
    assert flip_energy((3, 3, 12, 12), 2, 0) > B("8.15")
    assert flip_energy((1, 1, 2, 2), 3, 2) > B("6.81")
    assert edge_sum(3) > 2 * B(3).zeta(3)
    print("All nonrectangular surviving classes exceed their cutoffs.")


if __name__ == "__main__":
    verify()
