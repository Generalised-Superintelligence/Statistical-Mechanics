"""Independent p=3 Hermite coefficient and Fourier rectangle certificate.

No use of the beta expansion, reference trig interpolation, or bilinear
d-plus-B corner tests in the original checker. Uses rigorous Gauss–Legendre
quadrature, exact fixed-point integer dot products, separate cell minima.
"""

import argparse
from functools import lru_cache
import time
import numpy as np
from flint import arb as A, ctx

ctx.dps = 36
S = 1 << 23
L = 1 << 30
TABLE = 8192
GRID = 40
Q_ORDER = 20
CUTOFF = 40
PI = A.pi()
EULER = A(1).exp()
ZERO = A(0)


def lower(a, scale=S):
    return int((scale * a).lower().floor().unique_fmpz())


def upper(a, scale=S):
    return int((scale * a).upper().ceil().unique_fmpz())


def fixed_lows(values):
    return np.array([lower(v) for v in values], dtype=np.int64)


def fixed_highs(values):
    return np.array([upper(v) for v in values], dtype=np.int64)


@lru_cache(None)
def gauss():
    nodes = A.legendre_p_root
    return tuple(nodes(Q_ORDER, j, weight=True) for j in range(Q_ORDER))


@lru_cache(None)
def integer_cells():
    return [(A(j) + (a + 1) / 2, w / 2) for j in range(CUTOFF) for a, w in gauss()]


def gauss_error(M, N=CUTOFF, q=A(2) / 5):
    # Truncate an analytic function's Taylor series about each midpoint
    # at degree 2Q_ORDER-1. Positive quadrature integrates the truncation.
    return 2 * N * M * q ** (2 * Q_ORDER) / (1 - q)


def checked_float(a):
    x = float(a.mid())
    v = A(x)
    assert a > 0 and x > 0 and abs(a - v) < A(1) / 2**49 * a
    assert 2**-900 < x < 2**100
    return x


def column_sum(values):
    values = values.copy()
    while len(values) > 1:
        n = len(values) // 2
        summed = values[: 2 * n : 2] + values[1 : 2 * n : 2]
        values = np.concatenate([summed, values[-1:]]) if len(values) % 2 else summed
    return float(values[0])


@lru_cache(None)
def direct_B(h):
    m = A(2 * h + 1) / 2
    a_start, b_start, mul, inv = [], [], [], []
    origins = []
    for v, w in integer_cells():
        c = (1 + (-v * (1 - 1 / (2 * m))).exp()) ** -2 * (1 + (-v * (1 + 1 / (2 * m))).exp()) ** -2
        factor = 2 * v * w * (-2 * v).exp()
        a_start.append(checked_float(factor * (1 - c)))
        b_start.append(checked_float(factor * c))
        mul.append(checked_float((v / m).exp()))
        inv.append(checked_float((-v / m).exp()))
        # Direct quadrature for the intercept, with no stripe-energy subtraction.
        z = v / (2 * m)
        origins.append(8 * w * z * z.coth() / (v.cosh() + z.cosh()) ** 2)

    # Analytic in disks of radius 5/4 about the unit midpoints.
    # Re(1+exp(-(1+-eps)*v))>=1, so |C|<=1. Re(v)>=-3/4.
    assert A(3) < PI and EULER**3 < 21
    g_err = gauss_error(2700)
    tail = 8 * (A(40) / A(".8") + 1 / A(".8") ** 2) * A(-32).exp()
    tail += 2 * (A(20) + A(1) / 4) * A(-80).exp()
    # Initial conversion error <2^-49. At most 512 products of positive
    # normal numbers and ten positive-addition stages. Use the safe combined
    # relative error ((1+2^-47)^530-1) and integral magnitude bound 14.
    round_err = 14 * ((1 + A(1) / 2**47) ** 530 - 1)
    assert g_err + tail + round_err < A("0.000000002")
    clo = A("0.000000002")
    left, right, q, r = map(np.array, (a_start, b_start, mul, inv))
    B = [A(0)]
    for l in range(1, 2 * h + 1):
        left *= q
        right *= r
        assert left.min() > 2**-900 and right.min() > 2**-900
        loss = column_sum(left + right)
        B.append((2 / (2 - A(l) / m) ** 2 - A(loss) + A(0, clo)) / m**2)
    # Complex modulus of 8*z*coth(z)/D^2 is <=512 on these disks.
    origin_tail = 32 * ((1 + 40 / (2 * m)) / 2 + 1 / (8 * m)) * A(-80).exp()
    origin_error = gauss_error(512) + origin_tail
    d0 = sum(origins) + A(0, origin_error)
    return tuple(B), d0


def alias_integral(n):
    # dnu(t) <= t^2 dt supported above 6.
    nn = A(n)
    return (-6 * nn).exp() * (36 / nn + 12 / nn**2 + 2 / nn**3)


def finite_coeffs(h):
    m = A(2 * h + 1) / 2
    B, d0 = direct_B(h)
    C = [A(0)] + [
        B[2 * h + 1 - n] + 2 * B[max(h + 1 - n, 0)] + 2 * B[max(h - n, 0)]
        for n in range(1, 2 * h + 1)
    ]
    high_alias = alias_integral(h + 1) / (1 - A(-6).exp())
    m_high = sum(C[h + 1 :]) * m + m * high_alias
    assert m_high < A(".335")
    d0_alias = 16 * m * alias_integral(2 * m)
    assert d0 > A("2.6") and d0 + d0_alias < A("2.68")
    left = C.copy()
    sides = []
    for n in range(h + 1, 2 * h + 1):
        b = h - (2 * h - n) // 4
        a = n - b
        assert 1 <= a <= b <= h
        left[a] -= C[n]
        left[b] -= C[n]
        sides.append((a, b, n))
    running = A(0)
    for j in range(h, 1, -1):
        running += left[j]
        assert running > 2 * high_alias, (h, j, running)
    # Only missing mass (delta_n - principal geometric coefficient)
    # enters the adverse lower bound for A. Positive offset aliases can
    # simply be dropped from that estimate. This is a sharper discrete tail
    # bound than the continuum error, including at h=2.
    # Sum the n^2 weights with an exponential-geometric majorant.
    a_alias = A(0)
    for n in range(1, 2 * h + 1):
        a_alias += A(n * n) / (2 * m) * (6 * alias_integral(n + h) + alias_integral(4 * m - n))
    k = A(2 * h + 1)
    q = A(-6).exp()
    # integral(n) <= e^{-6(n-k)} integral(k) for n>=k.
    geometric_n2 = k * k / (1 - q) + 2 * k * q / (1 - q) ** 2 + q * (1 + q) / (1 - q) ** 3
    a_alias += alias_integral(k) * geometric_n2 / (2 * m)
    assert a_alias < A("0.00001")
    return m, C, d0, sides, a_alias, 6 * m * high_alias


def trig_tables():
    d, g = [], []
    for j in range(16 * TABLE + 1):
        z = A(j) / TABLE
        v = 1 - z.cos()
        k = v / z**2 if j else A(1) / 2
        dv, gv = lower(v), lower(k)
        assert A(dv + 2) / S >= v and A(gv + 2) / S >= k
        d.append(dv)
        g.append(gv)
    return np.array(d, dtype=np.int64), np.array(g, dtype=np.int64)


def grid_arguments(frequencies, count):
    reference = [lower(f, L) for f in frequencies]
    assert all(A(k + 2) / L >= f for k, f in zip(reference, frequencies, strict=True))
    scaled = np.array(reference, dtype=np.int64)
    assert int(scaled.max()) * (count - 1) * TABLE < 2**62
    num = TABLE * np.arange(count, dtype=np.int64)[:, None] * scaled
    denom = GRID * L
    index = (num + denom // 2) // denom
    assert index.min() >= 0 and index.max() <= 16 * TABLE
    return index


def table_samples(frequencies, count, table, kind, upper_bound):
    index = grid_arguments(frequencies, count)
    # Nearest sample with possible argument error 16/L from the frequency
    # enclosure. Delta is 1-Lipschitz and J=(1-cos z)/z^2 is 1/6-Lipschitz.
    error = A(1) / (2 * TABLE) + A(16) / L
    if kind == "J":
        error /= 6
    err = upper(error) + 2
    return np.maximum(0, table[index] + (err if upper_bound else -err))


def exact_product(a, b):
    # For nonnegative int64 data all partial products and sums are
    # bounded above by each complete entry. Check a global overflow bound.
    assert a.dtype == np.int64 and b.dtype == np.int64
    assert a.min() >= 0 and b.min() >= 0
    if b.ndim == 1:
        colmax = int(b.sum())
    else:
        colmax = int(b.sum(axis=0).max())
    assert int(a.max()) * colmax < 2**62
    return a @ b


def projection(m, C, tables):
    moment = [C[n] * n * n / m for n in range(1, len(C))]
    assert 1 / m + sum(moment) < A("2.5")
    yK = table_samples([A(n) / m for n in range(1, len(C))], 8 * GRID + 1, tables[1], "J", False)
    lo = fixed_lows(moment)
    A_lower = exact_product(yK, lo) // S + lower(1 / (2 * m))
    hi = 1 / (2 * m) + sum(moment) / 2
    return A_lower, hi


def mix_row(frequencies_x, frequencies_y, masses, tables, slack, cap_slack):
    yK = table_samples(frequencies_y, 7 * GRID // 2 + 1, tables[1], "J", True)
    xD = table_samples(frequencies_x, 8 * GRID + 1, tables[0], "D", True)
    weights = fixed_highs([w * b * b for w, b in zip(masses, frequencies_y, strict=True)])
    assert int(yK.max()) * int(weights.max()) + S < 2**62
    combined = (yK * weights + S - 1) // S
    prod = (exact_product(xD, np.ascontiguousarray(combined.T)) + S - 1) // S + upper(slack)
    cap = 2 * combined.sum(axis=1) + upper(cap_slack)
    return prod, cap


def finite_data(h, tables):
    m, C, d0, sides, a_alias, p_alias = finite_coeffs(h)
    ax, a_upper = projection(m, C, tables)
    ax -= upper(a_alias)
    x = [A(v) / m for row in sides for v in row]
    y = [A(v) / m for row in sides for v in row[::-1]]
    mass = [m * C[n] for _, _, n in sides for k in range(3)]
    prod, cap = mix_row(x, y, mass, tables, p_alias, p_alias)
    return ax, prod, cap, lower(d0), m


def b_independent(u):
    val = A(0)
    for v, w in integer_cells():
        z = (-v).exp()
        val += 2 * v * w * ((-(2 - u) * v).exp() - (-(2 + u) * v).exp()) / (1 + z) ** 4
    # M=2700 also bounds this positive unsplit integrand on each disk.
    tail = 2 * (A(40) + 1) * A(-40).exp()
    return val + A(0, gauss_error(2700) + tail)


def wide_data(tables):
    m, C, d0, sides, a_alias, p_alias = finite_coeffs(256)
    ax, at_zero_upper = projection(m, C, tables)
    assert at_zero_upper + A(".00029") < A("1.25")
    ax -= upper(A(".00029"))
    xx, yy, weights = [], [], []
    for j in range(4):
        for root, weight in gauss():
            z = (A(j) + (root + 1) / 2) / 4
            a = 1 - 3 * z / 4
            b = 1 - z / 4
            c = 2 - z
            xx.extend((a, b, c))
            yy.extend((c, b, a))
            val = b_independent(z) * weight / 8
            weights.extend((val,) * 3)
    assert sum(weights[::3]) < A(".335")
    # Analytic on disks of radius 2/5 about quarter-cell midpoints.
    # |b(z)|<8, |Delta|<26 and |w_y|<40 imply |b B|<25000.
    # Positive unit-interval quadrature therefore costs less than 10^-10.
    assert 2 * A(25000) * (A(5) / 16) ** 40 / (1 - A(5) / 16) < A("1e-10")
    prod, cap = mix_row(xx, yy, weights, tables, A(".008300001"), A(".001500001"))
    return ax, prod, cap, lower(A(8) / 3 - A(".000032")), m


def radial_table():
    return np.array(
        [
            [upper(PI * GRID / (i + A(i * i + j * j).sqrt())) for j in range(7 * GRID // 2 + 1)]
            for i in range(GRID // 2, 8 * GRID + 1)
        ],
        dtype=np.int64,
    )


def elementary_regions():
    # Small x: d(x)>=2.6-pi*x-10^-5*x^2; the radial cost is <=pi*x/2,
    # and P(x,y)<=.335*(9/4)*x^2. Use x=y=1/2 in adverse terms.
    m = A(5) / 2
    assert (
        A("2.6") - PI / 2 - A(".00001") / 4 - PI / 4 - A(".335") * 9 / 64 - A(".022") / (16 * m**3)
        > 0
    )
    # y>=3.5: paired triangular increments sum to <=9 since
    # Delta_a+Delta_b+Delta_(a+b)<=9/2 and every factor is <=2.
    # The M lower bound can be frozen at x=y=3.5.
    z = A(7) / 2
    assert PI * (2 * z - z * A(2).sqrt()) - A(".022") * z**4 / m**3 > A("2.68") + 9 * A(".335")


def cover(h, tables, radial, wide=False):
    ax, prod, cap, d0, m = wide_data(tables) if wide else finite_data(h, tables)
    q = GRID
    i = np.arange(q // 2, 8 * q + 1, dtype=np.int64)
    j = np.arange(7 * q // 2 + 1, dtype=np.int64)
    coeff = upper(A(".022") / m**3)
    xs = (coeff * i * i + q * q - 1) // (q * q)
    D = d0 - (upper(PI) * i + q - 1) // q + ax[i] * i * i // (q * q)
    B = ax[: len(j)] - prod[i] - radial - xs[:, None]
    # Prove each cell freezes a single lower bound for d and a separate
    # lower bound for A-P-C. Use exact rational curvature margins.
    loB = np.minimum.reduce([B[:-1, :-1], B[:-1, 1:], B[1:, :-1], B[1:, 1:]])
    ilo = i[:-1, None]
    den = 8 * q * q * ilo**3
    loB -= (S * (4 * ilo**3 + 5 * q**3) + den - 1) // den
    loD = np.minimum(D[:-1, None], D[1:, None]) - upper(A(3) / (8 * q * q))
    lower_total = loD + loB * j[1:] ** 2 // (q * q)
    mask = j[None, :-1] <= ilo + 1
    scores = np.maximum(loB, lower_total)
    if (scores[mask] <= S // 100).any():
        u, v = np.argwhere(mask & (scores <= S // 100))[0]
        raise AssertionError(
            (h, wide, int(i[u]), int(j[v]), int(loB[u, v]), int(lower_total[u, v]))
        )
    far = None
    if h >= 3:
        far = ax[: len(j)] - cap - radial[-1] - xs[-1]
        far = int(far.min()) - upper(A(4) / (8 * q * q))
        assert far > S // 100, (h, wide, far)
    return int(scores[mask].min()), far


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--just", type=int, action="append")
    opts = parser.parse_args()
    start = time.monotonic()
    elementary_regions()
    tables = trig_tables()
    rad = radial_table()
    if opts.just:
        tests = opts.just
    elif opts.quick:
        tests = [2, 3, 4, 5, 8, 16, 64, 128, 255, 256]
    else:
        tests = list(range(2, 257))
    seen = []
    far_seen = []
    for h in tests:
        score, far = cover(h, tables, rad, wide=h == 256)
        seen.append((score, h))
        if far is not None:
            far_seen.append((far, h))
        if (
            opts.just
            or opts.quick
            or h in [2, 3, 4, 5, 6, 7, 8, 10, 16, 32, 64, 128, 192, 255, 256]
        ):
            print(h, "wide" if h == 256 else "finite", score, far, "units", f"1/{S}", flush=True)
    print("Minimum rectangle score:", min(seen))
    if far_seen:
        print("Minimum far score:", min(far_seen))
    print("Time (seconds):", round(time.monotonic() - start, 2))


if __name__ == "__main__":
    assert __debug__, "Run with asserts enabled."
    main()
