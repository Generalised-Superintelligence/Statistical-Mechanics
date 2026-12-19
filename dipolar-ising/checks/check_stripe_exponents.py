"""Uniform first-stripe crossing certificate for inverse powers p>=3.

Uses python-flint only. It verifies inequalities from the Jacobi/per-site
certificate on 3 <= p <= 5, then gives an Abel argument for every p>=5.
No optimizer, quadrature black box or approximate data file is used.
"""

from collections import defaultdict
from flint import arb, ctx

ctx.dps = 32
pi = arb.pi()
small = arb(1) / 50
large = 18

# Rounded-up uniform tails for theta sums and for their derivatives
# in c=cos(x).
error_direct = arb(0, arb("1.1e-19"))
error_poisson = arb(0, arb("1e-42"))


def theta_entries(t, poisson):
    """Return theta at 0, pi/2, pi, and the cos-derivative at 0, pi/2."""
    if poisson:
        root = (pi / t).sqrt()

        def one(x, mode):
            value, deriv = arb(0), arb(0)
            for j in range(-3, 4):
                z = x + 2 * j * pi
                h = (-(z * z) / (4 * t)).exp()
                value += h
                if mode == 0:
                    deriv += (1 / (2 * t) - (z * z) / (4 * t * t)) * h
                elif mode == 1:
                    deriv += z / (2 * t) * h
            return root * value + error_poisson, root * deriv + error_poisson

        u, du = one(arb(0), 0)
        h, dh = one(pi / 2, 1)
        v, _ = one(pi, 2)
        return u, h, v, du, dh

    u = h = v = arb(1)
    du = dh = arb(0)
    for n in range(1, 7):
        decay = 2 * (-(n * n) * t).exp()
        u += decay
        h += (1, 0, -1, 0)[n % 4] * decay
        v += (-1) ** n * decay
        du += n * n * decay
        dh += n * (0, 1, 0, -1)[n % 4] * decay
    return tuple(x + error_direct for x in (u, h, v, du, dh))


def t_cells():
    def rows(first, count, den, poisson):
        width = arb(1) / den
        for i in range(first, count):
            cell = arb((arb(i) + arb(1) / 2) / den, width / 2)
            u, h, v, du, dh = theta_entries(cell, poisson)
            margin = v * du + u * (3 * dh - 4 * (h - v))
            curvature = 2 * u * (dh - (h - v))
            # Only one term of this manifestly positive sum is needed.
            ep = (-cell).exp()
            positive_mixed = 8 * v * v * ep * ep / (1 - ep) ** 4
            yield cell.log(), width * margin, width * curvature, width * positive_mixed

    yield from rows(40, 2000, 2000, True)
    yield from rows(2000, 8000, 2000, False)
    yield from rows(1600, 400 * large, 400, False)


def verify_heat_range():
    assert 4 * 49 * arb(-49).exp() < arb("1.1e-19")
    assert 4 * (50 * pi).sqrt() * (25 + 625 * (9 * pi) ** 2) * (-49 * pi * pi / 4).exp() < arb(
        "1e-42"
    )
    terms = list(t_cells())
    b = pi * pi / 16
    tail_small = 210 * (b / small).gamma_upper(arb(3) / 2) / b ** (arb(3) / 2)
    tail_large = 96 * arb(-large).exp() * (large * large + 2 * large + 2)
    tails = arb(0, tail_small + tail_large)

    # Width 0.0025 in a=p/2. The interval samples the entire bin in a,
    # including the boundary, and Riemann integration samples each t cell.
    step = arb(1) / 400
    worst_d_a_small, worst_d_a_large = -arb(10), -arb(10)
    worst_c, worst_A = arb(10), arb(10)
    for idx in range(600, 1000):
        a = arb((arb(idx) + arb(1) / 2) * step, step / 2)
        exponent = a - 1
        margin = curvature = mixed = arb(0)
        for logt, d, c, A in terms:
            weight = (exponent * logt).exp()
            margin += weight * d
            if idx < 760:
                curvature += weight * c
                mixed += weight * A
        normalization = a.gamma()
        margin = (margin + tails) / normalization
        if idx < 760:
            curvature = (curvature + tails) / normalization
            mixed /= normalization
            assert margin < arb(".48"), (a, margin)
            assert curvature > arb(".64"), (a, curvature)
            assert mixed > arb(".8"), (a, mixed)
            worst_d_a_small = max(worst_d_a_small, margin.upper())
            worst_c = min(worst_c, curvature.lower())
            worst_A = min(worst_A, mixed.lower())
        else:
            assert margin < 0, (a, margin)
            worst_d_a_large = max(worst_d_a_large, margin.upper())

    print("3 <= p <= 3.8     upper D =", worst_d_a_small)
    print("3 <= p <= 3.8     lower c =", worst_c)
    print("3 <= p <= 3.8     lower A =", worst_A)
    print("3.8 <= p <= 5     upper D =", worst_d_a_large)
    print("heat tails             <=", tail_small + tail_large)


def verify_abel():
    cutoff = 64
    by_radius = defaultdict(int)
    for n in range(-cutoff, cutoff + 1):
        for y in range(-cutoff, cutoff + 1):
            r2 = n * n + y * y
            if 0 < r2 <= cutoff**2:
                cos_half = (1, 0, -1, 0)[n % 4]
                sin_half = (0, 1, 0, -1)[n % 4]
                by_radius[r2] += (
                    n * n * (1 - 2 * (y % 2))
                    - 4 * (cos_half - (1 - 2 * (n % 2)))
                    + 3 * n * sin_half
                )

    assert by_radius[1] == 0 and by_radius[2] == -8
    total, max_prefix = arb(0), -arb(10)
    for r2, coefficient in sorted(by_radius.items()):
        if r2 == 1:
            continue
        total += coefficient / (arb(r2**2) * arb(r2).sqrt())
        assert total < 0, (r2, total)
        max_prefix = max(max_prefix, total.upper())

    # A point of radius >64 has max norm >=46. Bound |coefficient|
    # by |r|^2 + 3|r| + 8. A shell of max norm k has exactly 8k points.
    # Sum the resulting k^-2 bound by the integral from 45.
    tail = 8 * (1 + arb(3) / 46 + arb(8) / 46**2) / 45
    assert total + tail < 0
    print("p=5 maximum nontrivial radial prefix:", max_prefix)
    print("p=5 whole prefix through radius 64:  ", total)
    print("p=5 bound on any omitted tail:       ", tail)
    print("Abel summation verifies D<0 for every p>=5.")


if __name__ == "__main__":
    verify_heat_range()
    verify_abel()
