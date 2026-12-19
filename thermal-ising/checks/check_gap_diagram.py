"""Excitation changes within a phase and level counts near a stripe crossing."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from math import isqrt

from flint import arb as A, ctx
from check_edge_runs import crossing, edge_sum, single
from check_first_stripe import estimate, make_line

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

ctx.dps = 45
PI = A.pi()
ALPHA = A(3).sqrt() / PI


def first_thresholds():
    kernel = make_line(PI)

    def total(f):
        return estimate(kernel, PI, f, 1)

    c = total(lambda n: (1, 0, -1, 0)[n % 4] - (-1) ** n)
    j = total(lambda n: n)
    delta = 3 * A(3).zeta() - 4 * total(lambda n: 1)
    S = 3 * A(3).zeta() - 8 * c - 4 * total(lambda n: (-1) ** n)
    P = 2 * S - 4 * (1 - c)
    Q = 4 * S - 16 * (1 - c) + 2 * A(2).sqrt()
    start, end = c - (S - P) / 4, c - (P - Q) / 4
    assert 0 < start < end < c < j
    pair = 2 * delta - 4 * (1 - j)
    change = 1 - delta / 4
    assert pair < A("1.504") < delta
    assert j < change < crossing(1)
    k = 4 * A(".05779") - A(".026")
    assert 6 * k + 24 * A(".01319") > pair and 8 * k > pair
    assert delta + 4 * j - 3 * A(3).zeta() > 0
    for name, value in [
        ("Neel spin to pair", start),
        ("Neel pair to square", end),
        ("Width one, pair to spin", change),
        ("Gap at J*", pair),
    ]:
        print(name, value.str(22))


def columns():
    images = make_line(2 * PI)
    assert 4 * (crossing(6) - PI**2 / 3 - estimate(images, 2 * PI, lambda n: 1, 1)) > A("2.6")
    assert 4 * (PI**2 / 6 - A(3).zeta() + edge_sum(3)) < A("2.6")
    assert 4 * (crossing(3) - PI**2 / 6) > A("2.6")
    for h in (3, 4, 5):
        for w in (h, h + 1):
            for x in range(1, w - 1):
                assert single(x, w, h) - single(0, w, h) > A("2.6")


def offset(edge, t):
    return 4 * (t * edge + A(2).zeta(t) - t * A(3).zeta(t))


def minimizer(w):
    if w < 16:
        ell = edge_sum(w)
    else:
        ell = PI**2 / (6 * w * w) + A(0, A(41) / 400 ** min(w, 40))
    # Use the asymptotic length as a guess. The two slope tests certify it.
    n = max(1, int(float(w * ALPHA) + 0.5))
    if n > 1 and ell > A(3).zeta(n):
        n -= 1
    if ell < A(3).zeta(n + 1):
        n += 1
    assert (n == 1 or ell < A(3).zeta(n)) and ell > A(3).zeta(n + 1)
    return ell, n, offset(ell, n)


def counts(ab):
    a, b = ab
    _, _, cost = minimizer(a)
    best = None
    runner = None
    worst = 0
    total = 0
    for h in range(a, b):
        ell1, m, cost1 = minimizer(h + 1)
        assert cost1 < cost
        guess = max(1, int(float(ALPHA * A(2 * h).sqrt())))
        left, right = max(m - guess, 1), m + guess
        while left > 1 and offset(ell1, left - 1) < cost:
            left -= 1
        while offset(ell1, left) > cost:
            left += 1
        while offset(ell1, right + 1) < cost:
            right += 1
        while offset(ell1, right) > cost:
            right -= 1
        assert 1 <= left <= m <= right
        assert offset(ell1, left) < cost and offset(ell1, right) < cost
        assert (left == 1 or offset(ell1, left - 1) > cost) and offset(ell1, right + 1) > cost
        count = right - left + 1
        total += count
        discrepancy = abs(A(count) - 2 * ALPHA * A(2 * h).sqrt())
        worst = max(worst, float(discrepancy))
        gap = min(A(3).zeta(m) - ell1, ell1 - A(3).zeta(m + 1)) * 4
        unit = 10**18
        t = gap * (h + 1) ** 3 * unit
        lo = int(t.lower().floor().unique_fmpz())
        hi = int(t.upper().ceil().unique_fmpz())
        assert 0 < lo <= hi
        item = (lo, hi, h + 1, gap.str(10))
        if best is None or lo < best[0]:
            runner, best = best, item
        elif runner is None or lo < runner[0]:
            runner = item
        cost = cost1
    assert runner is None or runner[0] > best[1]
    return best, worst, total


def run(limit, jobs):
    assert limit >= 3
    first_thresholds()
    columns()
    # This wider scan illustrates the asymptotic law. No finite upper limit
    # is used for the theorem or for the exact rule on possible length ties.
    block = max(32, isqrt(limit))
    with ProcessPoolExecutor(jobs) as pool:
        rows = list(
            pool.map(counts, [(a, min(a + block, limit + 1)) for a in range(3, limit + 1, block)])
        )
    print("For h=3 through", limit, "strictly cheaper lengths", sum(r[2] for r in rows))
    print("Largest count discrepancy from 2 sqrt(6h)/pi", max(r[1] for r in rows))
    order = sorted(r[0] for r in rows)
    lo, hi, w, gap = order[0]
    assert len(order) == 1 or order[1][0] > hi
    print(f"Smallest rescaled separation in [{lo},{hi}] times 10^-18 at width {w}, gap {gap}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit", type=int, default=1024)
    cli.add_argument("--jobs", type=int, default=1)
    args = cli.parse_args()
    run(args.limit, args.jobs)
