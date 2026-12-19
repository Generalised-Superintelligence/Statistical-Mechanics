"""Shapes with nearest mixed square four or six at s3, s4 and s5."""

from functools import cache
from itertools import product

from flint import arb as A
from check_edge_runs import crossing, edge_sum, rectangle, single

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def shapes(w, h):
    J = crossing(h)
    edge = edge_sum(w)
    optimum = next(t for t in range(1, w + 1) if edge > A(3).zeta(t + 1))
    if optimum > 1:
        assert edge < A(3).zeta(optimum)
    target = rectangle(1, optimum, 0, w, h)
    # The complete list is needed through the minimum of the narrower phase.
    upper = single(0, h, h)
    assert target < upper

    @cache
    def pair(dx, dy):
        norm = A(dx * dx + dy * dy)
        return 4 * (1 / (norm * norm.sqrt()) - J * int(norm == 1))

    @cache
    def across(P, Q, distance):
        return sum(pair(abs(x - y), distance) for x in P for y in Q)

    @cache
    def cost(P, length):
        width = len(P)
        assert max(P) - min(P) == width - 1 and min(P) // w == max(P) // w
        line = sum(single(x % w, w, h) for x in P)
        line += sum((width - d) * pair(d, 0) for d in range(1, width))
        return length * line + sum((length - r) * across(P, P, r) for r in range(1, length))

    def last(P, other=0):
        # The added row is at the far end, all opposite-sign distances
        # to the other slab have vertical component at least length+1.
        for length in range(1, 128):
            penalty = 4 * len(P) * other * A(3).zeta(length + 1)
            if cost(P, length + 1) - cost(P, length) > penalty:
                return length
        raise ArithmeticError(("no cutoff", w, h, P, other))

    def two_slabs():
        # Vertical reversal allows the longer row to come first for an L,
        # and the leftmost row to come first for two opposing rectangles.
        for x in range(w):
            for y in range(x + 2, w + 1):
                for z in range(x + 1, y):
                    P = tuple(range(x, y))
                    yield P, tuple(range(x, z)), 1
                    yield P, tuple(range(z, y)), 1
        for a, b in product(range(1, w + 1), repeat=2):
            yield tuple(range(w - a, w)), tuple(range(w, w + b)), -1

    counts = [0, 0, 0]
    best = A(1000)
    max_len = 0
    for a in range(2, w + 1):
        for x in range(w + 1 - a):
            P = tuple(range(x, x + a))
            for length in range(1, last(P) + 1):
                e = cost(P, length)
                assert (e - rectangle(a, length, x, w, h)).contains(0)
                assert e > upper
                best = min(best, e.lower())
                max_len = max(max_len, length)
                counts[0] += 1
    if h <= 4:
        for P, Q, sign in two_slabs():
            m = last(P, len(Q) if sign < 0 else 0)
            n = last(Q, len(P) if sign < 0 else 0)
            max_len = max(max_len, m, n)
            for L, K in product(range(1, m + 1), range(1, n + 1)):
                e = cost(P, L) + cost(Q, K)
                e += sign * sum(across(P, Q, i + j + 1) for i in range(L) for j in range(K))
                assert e > upper, (h, w, P, Q, L, K, e, upper)
                best = min(best, e.lower())
                counts[1 if sign == 1 else 2] += 1
    print(
        f"h={h} w={w} length={optimum} cost={target.str(14)}",
        "other shapes checked",
        counts,
        "max length",
        max_len,
        "lower bound",
        best.str(14),
    )


if __name__ == "__main__":
    for h in range(3, 6):
        for w in (h, h + 1):
            shapes(w, h)
