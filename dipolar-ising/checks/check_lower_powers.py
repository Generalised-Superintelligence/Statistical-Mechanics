"""A two-marginal certificate for all h >= 2 and 2 < p <= 3.
Scale S=10^8 unless explicitly stated. All mesh decisions are integers or Arb
enclosures. Nonnegative integer dot products fit exactly in binary64. Use
--integer for a slower run on integer arrays alone. Requires numpy, python-flint.
"""

from flint import arb as R, arb_mat, ctx
import numpy as np
from math import factorial
from functools import lru_cache
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
ctx.prec = 128
S = 10**8
F = 10**7  # fast product factor for the triangle left matrix
B = 10**6  # fast product factor for the rational kernels
Q = 48  # central cell count per unit
ZQ = 144  # quadrature cells per unit
P = 20  # power cells per unit
U = 1024  # density grid, and panels at large h
H = 256  # first h covered by one continuum enclosure
SUB = 2048  # trig samples per unit
CENTER = 11
FAR = 160
COARSE = 4
PI = R.pi()
I = np.int64
DOT = I if "--integer" in sys.argv else np.float64
assert 10 * F == S and 100 * B == S and 8 * F * S < 2**53 and 32 * B * S < 2**53
Z = [R(j) / ZQ for j in range(27 * ZQ // 2 + 1)]
xs = np.arange(Q // 4, CENTER * Q + 1, dtype=I)
ys = np.arange(5 * Q + 1, dtype=I)
X = [R(int(v)) / Q for v in xs]
Y = [R(int(v)) / Q for v in ys]
mxs = np.arange(CENTER * COARSE, FAR * COARSE + 1, dtype=I)
mys = np.arange(5 * COARSE + 1, dtype=I)
powers = [2 + R(i) / P for i in range(P + 1)]
NP = len(powers)


def lo(x):
    return int((x * S).lower().floor().unique_fmpz())


def hi(x):
    return int((x * S).upper().ceil().unique_fmpz())


def arr(M, convert):
    return np.array(
        [[convert(M[i, j]) for j in range(M.ncols())] for i in range(M.nrows())], dtype=I
    )


def up(n, d):
    return (n + d - 1) // d


def dot(a, b):
    # Caller verifies factor and column-sum bounds once outside tight loops.
    return (np.ascontiguousarray(a, dtype=DOT) @ np.ascontiguousarray(b, dtype=DOT)).astype(
        I, copy=False
    )


def weights():
    low, high = [], []
    factors = [R(0)] + [
        (-max(abs((l / 2).log()), abs((r / 2).log())) ** 2 / (8 * P**2)).exp()
        for l, r in zip(Z[1:-1], Z[2:])
    ]
    for p in powers:
        v, w = [R(0)] * len(Z), [R(0)] * len(Z)
        c = 2 ** (3 - p)
        for k, (l, r) in enumerate(zip(Z[:-1], Z[1:])):

            def moment(t):
                return c * (r**t - (l**t if k else 0)) / t

            m0, m1 = moment(p), moment(p + 1)
            a, b = ZQ * (r * m0 - m1), ZQ * (m1 - l * m0)
            assert a > 0 and b > 0
            for i, value in [(k, a), (k + 1, b)]:
                v[i] += value * factors[k]
                w[i] += value
        low.append(v)
        high.append(w)
    return arb_mat(low), arb_mat(high)


def err(C):
    return C * (R(8) / ZQ).exp() / (8 * ZQ**2)


def common(tabs):
    low, high = tabs
    # Upper D. Transfer (z^2+1/16)^(-2) to the quadrature weights.
    weights = np.array(
        [
            [hi(high[i, k] / ((z * z + R(1) / 16) ** 2 * (1 - err(72)))) for k, z in enumerate(Z)]
            for i in range(NP)
        ],
        dtype=I,
    )
    assert weights.min() >= 0 and max(weights.sum(axis=1)) < 32 * S
    wk = np.ascontiguousarray(weights.T, dtype=DOT)
    zz = np.arange(len(Z), dtype=I) ** 2
    xx = (xs * (ZQ // Q)) ** 2
    yy = (ys * (ZQ // Q)) ** 2
    numer = (zz + ZQ**2 // 16) * S
    den = zz[None, :] + xx[:, None]
    first = up(numer, den)
    assert 0 < first.min() and first.max() <= S
    D = np.empty((NP, len(X), len(Y)), dtype=I)
    for i in range(0, len(xx), 8):
        d = den[i : i + 8, None, :] + yy[None, :, None]
        other = up(numer, d)
        assert other.min() > 0 and other.max() <= S
        pair = up(first[i : i + 8, None, :] * other, S * (S // B))
        D[:, i : i + 8, :] = np.moveaxis(up(dot(pair, wk), B), 2, 0)
    # Large y. Lower bound for (I(5,5)-d(0)_principal)/w before integration.
    # q=1+z^2/2+5z^4/48+z^6/90 <= V/4. Take positive numerator
    # at the left and positive denominator at the right.
    l0, l1, l2 = R(1) / 2 - R(11) / 150, R(5) / 48 - R(1) / 625, R(1) / 90 - R(1) / 93750
    hh = []
    for l, r in zip(Z[:-1], Z[1:]):
        num = l0 + l1 * l**2 + l2 * l**4
        den = (1 + r * r / 25) * (1 + r * r / 50) * (1 + r * r / 2 + 5 * r**4 / 48 + r**6 / 90)
        hh.append(num / den)
    HH = []
    for j, p in enumerate(powers):
        # The two endpoint loads are the attenuated masses of the whole z-cell.
        coeff = R(0)
        for k, (l, r) in enumerate(zip(Z[:-1], Z[1:])):
            if k:
                atten = (-max(abs((l / 2).log()), abs((r / 2).log())) ** 2 / (8 * P**2)).exp()
                coeff += hh[k] * atten * 2 ** (3 - p) * (r**p - l**p) / p
        HH.append(lo(coeff))
    return D, np.array(HH, dtype=I)


def lower_W(x, t0, t1):
    # t1*x <= 2.2.
    a, b = x.cos() + (t1 * x).cos(), x.cos() + (t0 * x).cos()
    if a > 0:
        return a * a
    if b < 0:
        return b * b
    return R(0)


def axes(tabs, t0, t1):
    low, high = tabs
    W = [(z.cosh() + (z * t1).cosh()) ** 2 for z in Z]
    V = [(z.cosh() + (z * t0).cosh()) ** 2 for z in Z]
    A0, A1 = 2 * (1 + t0**2), 2 * (1 + t1**2)
    B0 = (5 + 6 * t0**2 + 5 * t0**4) / 12
    bz = [B0] + [(v - 4 - A0 * z * z) / z**4 for v, z in zip(V[1:], Z[1:])]
    by = [B0] + [((y.cos() + (t0 * y).cos()) ** 2 - 4 + A0 * y * y) / y**4 for y in Y[1:]]
    assert min(by) > R(".07") and min(bz) > R(".4")
    mat = []
    for y, b in zip(Y, by):
        row = []
        sub = (A1 - y * y * b) * t1 * t1 / 3
        assert sub >= 0
        for z, M, w in zip(Z, bz, W):
            N = ((z * z * M + y * y * b) / (z * z + y * y) if z > 0 or y > 0 else B0) - sub
            row.append(N / w)
        mat.append(row)
    # Absolute z error on F/V bounded using B_z/V.
    AU = (high * arb_mat([[M / w] for M, w in zip(bz, W)])) / (1 - err(16))
    A = low * arb_mat(mat).transpose()
    for i in range(NP):
        for j in range(len(Y)):
            A[i, j] -= err(16) * AU[i, 0]
    del mat
    den = arb_mat(
        [
            [(1 / (z * z + x * x) + t0 * t0 / 3 - z * z * t0**4 / 45) / w for x in X]
            for w, z in zip(W, Z)
        ]
    )
    RL = low * den
    JU = (high * den) / (1 - err(48))
    for j, x in enumerate(X):
        v = lower_W(x, t0, t1) / (1 + err(48))
        for i in range(NP):
            RL[i, j] *= v
    return arr(A, lo), arr(RL, lo), arr(JU, hi), arr(AU, hi)[:, 0], V, W


def correction(h0):
    # Includes the reserve 10^(-8).
    m = R(2 * h0 + 1) / 2
    return np.array(
        [hi(R(".0081") ** (3 - p) * R(".012") ** (p - 2) * m ** (p - 6)) + 1 for p in powers],
        dtype=I,
    )


@lru_cache(None)
def sinh_table():
    us = [R(i) / U for i in range(U + 1)]
    table = [[u / 2 for u in us]]
    for z in Z[1:]:
        t = 1 / (2 * z)
        table.append([(z * u).sinh() * t for u in us])
    return arb_mat(table)


def density(tabs, V, W):
    low, high = tabs
    val = sinh_table()

    def coeff(tab, div):
        return arb_mat([[tab[i, j] / v for j, v in enumerate(div)] for i in range(NP)])

    top = arr((coeff(high, V) * val) / (1 - err(6)), hi)
    bot = arr((coeff(low, W) * val) / (1 + err(6)), lo)
    assert not top[:, 0].any() and not bot[:, 0].any()
    # Use convex increasing upper chords (increase slopes when necessary).
    slope = np.maximum.accumulate(np.diff(top, axis=1), axis=1)
    assert slope.min() >= 0
    top[:, 1:] = slope.cumsum(axis=1)
    assert top.max() < 51 * S // 100 and bot.min() >= 0 and (top >= bot).all()
    return top, bot


def bins(h, top, bot):
    if h == H:
        # Panel masses on a common integer scale 2 U S.
        weights = top[:, :-1] + top[:, 1:]
        masses = up(weights.sum(axis=1), 2 * U)
        # Trapezoidal excess and omitted midpoint errors.
        lowmass = (
            (bot[:, :-1] + bot[:, 1:]).sum(axis=1) // (2 * U)
            - up(S, 4 * U * U)
            - up(2 * S, (2 * H + 1) ** 2)
        )
        denom = 2 * U
        j = 2 * np.arange(U, dtype=I) + 1
        d = 20 * U
        legs = np.column_stack((d - 7 * j, d - 3 * j, 2 * d - 10 * j))
        dr = np.array(
            [hi(R(a) / (10 * (2 * H + 1)) + R(b) / d) for a, b in [(17, 7), (13, 3), (20, 10)]],
            dtype=I,
        )
    else:
        d = 2 * h + 1
        j = np.arange(1, h + 1, dtype=I)
        a, r = divmod(2 * j * U, d)

        def chord(v):
            return v[:, a] * (d - r) + v[:, a + 1] * r

        weights = up(2 * chord(top), d * d)
        masses = weights.sum(axis=1)
        # Maximum K'' <= 6. Charge the whole chord error once.
        lowmass = 2 * chord(bot).sum(axis=1) // (d * d) - up(6 * S, 8 * U * U)
        denom = 1
        b = 2 * (h - ((j - 1) // 3 if h < 32 else (3 * (j - 1) + 2) // 10))
        n = 2 * d - 2 * j
        legs = np.column_stack([n - b, b, n])
        dr = None
        assert np.all(np.diff(weights, axis=1) >= 0)
        assert (d * weights[:, -1] <= 2 * 51 * S // 100).all()
    excess = masses - lowmass
    assert weights.min() > 0 and masses.max() < 194 * S // 1000
    assert (excess >= 0).all() and (excess < S // 100).all()
    assert (legs[:, 0] + legs[:, 1] == legs[:, 2]).all()
    assert legs.min() > 0 and legs[:, :2].max() <= d and legs.max() <= 2 * d
    if h >= 32:
        # Moment bounds for the oscillatory estimate. Scale 10^6 for lengths.
        rad = 0 if dr is None else up(dr * B, S)
        ell = up(legs * B, d) + rad
        second = up(ell * ell, B)
        assert second.max() <= 5 * B
        # For panels first round their upper masses to S.
        bound = up(up(weights, denom) @ second, B)
        assert (bound < np.array([60, 126, 340]) * (S // 1000)).all(), (h, bound.max(axis=0))
    return weights, denom, excess, masses, legs, d, dr


@lru_cache(None)
def tables():
    # Second derivatives in absolute value <= 1, chord error < 4/S.
    delta, sn, g, sinc = [], [], [], []
    for j in range(2 * FAR * SUB + 1):
        t = R(j) / SUB
        a, b = t.sin_cos()
        d = 1 - b
        delta.append(hi(d))
        sn.append(hi(a))
        if j <= 10 * SUB:
            g.append(hi(d / (t * t) if j else R(1) / 2))
            sinc.append(hi(a / t if j else R(1)))
        assert max(d.rad(), a.rad()) * S < R(".01")
    return tuple(np.array(v + [v[-1]], dtype=I) for v in (delta, sn, g, sinc))


def trig(legs, den, coords, q, tab, absolute=False):
    num = coords[:, None] * legs * SUB
    d = den * q
    j, r = np.divmod(num, d)
    assert 0 < d < 10**6 and j.min() >= 0 and j.max() + 1 < len(tab)
    v = (tab[j] * (d - r) + tab[j + 1] * r) // d
    if absolute:
        v = np.abs(v)
    return v + 8


def factors(legs, d, dr, xx, yy, q):
    delta, sn, g, sinc = tables()
    L = legs.ravel()
    V = legs[:, ::-1].ravel()
    left = trig(L, d, xx, q, delta)
    right = up(trig(V, d, yy, q, g) * V**2, d**2)
    if dr is not None:
        rx = np.tile(dr, len(legs))
        ry = np.tile(dr[::-1], len(legs))
        a = up(xx[:, None] * rx, q)
        b = up(trig(V, d, yy, q, sinc, True) * V, d)
        assert 0 < a.min() and a.max() < S and max(ry) < S
        left += up(2 * a * trig(L, d, xx, q, sn, True) + a * a, 2 * S)
        right += up(2 * ry * b + ry * ry, 2 * S)
    left = np.minimum(left, 2 * S)
    right = np.minimum(right, 2 * S)
    assert min(left.min(), right.min()) >= 0
    return up(left, S // F).reshape(len(xx), -1, 3), right.reshape(len(yy), -1, 3)


def match(row):
    # Opposite quantiles of an integer histogram.
    ends = row.cumsum()
    total = ends[-1]
    cuts = np.unique(np.r_[0, ends, total - ends])
    ix = np.searchsorted(ends, cuts[:-1], side="right")
    iy = np.searchsorted(ends, total - cuts[1:], side="right")
    w = np.diff(cuts)
    assert (ix == iy[::-1]).all() and (w == w[::-1]).all()
    c = np.zeros_like(row)
    np.add.at(c, ix, w)
    assert (c == row).all()
    return ix, iy, w


def upper_product(table, mapping, denom):
    x, y = table
    i, j, w = mapping
    a = x[:, i, :].reshape(len(x), -1)
    # Round panel weights to S first, all products fit the exact range.
    b = up(y[:, j, :] * up(w, denom)[None, :, None], S).reshape(len(y), -1)
    assert max(b.sum(axis=1)) < 4 * S
    return up(dot(a, b.T), F)


def triangles(tabs, V, W, h0, h1):
    top, bot = density(tabs, V, W)
    cap = np.zeros((NP, len(xs), len(ys)), dtype=I)
    medium = np.zeros((NP, len(mys)), dtype=I)
    max_mass = np.zeros(NP, dtype=I)
    max_excess = np.zeros(NP, dtype=I)
    for h in range(h0, h1 + 1):
        weights, denom, excess, masses, legs, d, dr = bins(h, top, bot)
        max_mass = np.maximum(max_mass, masses)
        max_excess = np.maximum(max_excess, excess)
        core = factors(legs, d, dr, xs, ys, Q)
        if h >= 4:
            outer = factors(legs, d, dr, mxs, mys, COARSE)
        for i, row in enumerate(weights):
            mapping = match(row)
            fee = 6 * excess[i]
            cap[i] = np.maximum(cap[i], upper_product(core, mapping, denom) + fee)
            if h >= 4:
                medium[i] = np.maximum(
                    medium[i], upper_product(outer, mapping, denom).max(axis=0) + fee
                )
        if h % 32 == 0:
            print("    covered width", h, flush=True)
    return cap, medium, max_mass, max_excess


def oscillatory():
    # Psi(t)=min(2/y^2,t/(2+y^2 t/6)). Use mass, moments and largest density.
    s = R(".194")
    v = []
    for y in Y[:-1]:

        def psi(t):
            u = t / (2 + y * y * t / 6)
            return min(2 / (y * y), u).upper() if y > 0 else u

        avg = s * (
            R("1.3") * psi(R(".340") / s) + R("1.1") * psi(R(".126") / s) + psi(R(".060") / s)
        )
        err = R(".51") * PI / FAR * (2 * psi(R(4)) + 5 * psi(R(1)))
        v.append(hi(avg + err))
    return np.array(v, dtype=I)


def tail():
    def integ(k, b, c):
        c = R(c)
        return (-c * b).exp() * sum(
            factorial(k) * b ** (k - j) / (factorial(k - j) * c ** (j + 1)) for j in range(k + 1)
        )

    mass = integ(1, R("13.5"), 1) + 2 * integ(1, 5 * PI, "1.2") / (1 - 2 * (-6 * PI).exp())
    loss = 3 * integ(3, R("13.5"), 2) / 40
    assert mass < R(".000021") and loss < R("1e-8")
    assert 6 * mass + loss < R(".00014")
    assert 3 * (5 * PI / 2) ** 2 > R("13.5") ** 2
    assert ((1 + R(5).cos()) ** 2 - 4 + 50) / 625 > R(".07")
    print("Omissions (mass, axis)", mass, loss, flush=True)


def certify(tabs, common_parts, h0, h1):
    t1 = R(1) / (2 * h0 + 1)
    t0 = R(1) / (2 * h1 + 1) if h1 < H else R(0)
    D, HH = common_parts
    A, L, J, AU, V, W = axes(tabs, t0, t1)
    c = correction(h0)
    T, M, K, excess = triangles(tabs, V, W, h0, h1)
    assert c.min() > 0 and c.max() < S // 1000
    assert min(A.min(), L.min(), J.min(), AU.min(), D.min(), HH.min(), T.min()) >= 0
    assert max(J.max(), D.max(), L.max(), A.max(), AU.max(), HH.max(), T.max(), M.max()) < 32 * S
    big = HH - 1 - 9 * (K + 2100) - 625 * c
    coef = (-c)[:, None] * xs[None, :] ** 2 // (Q * Q)
    core = A[:, None, :] - D + coef[:, :, None] - 14000
    b = core - T
    # Curvature of L, bracket. A_yy <= .31 AU.
    i = xs[:-1][None, :]
    errL = up(
        5 * J[:, :-1] + up(13 * Q * J[:, :-1], i) + up(24 * Q**2 * J[:, :-1], i * i), 8 * Q**2
    )
    ac = up(31 * AU, 100)
    errB = up((ac + 8 * K + 2 * c)[:, None] + up(26 * Q**2 * D[:, :-1, 0], i * i), 8 * Q**2)
    branch1, branch2 = [], []
    for j0 in [0, 1]:
        lm = L[:, j0 : j0 + len(X) - 1] - errL
        for j1 in [0, 1]:
            bm = b[:, j0 : j0 + len(X) - 1, j1 : j1 + len(Y) - 1] - errB[:, :, None]
            branch1.append(bm)
            branch2.append(lm[:, :, None] + bm * ys[None, None, 1:] ** 2 // (Q * Q))

    def both(V):
        v = np.minimum.reduce(V)
        return np.minimum(v[:-1], v[1:])

    score = np.maximum(both(branch1), both(branch2))
    score[:, ys[None, :-1] > xs[:-1, None] + 1] = 32 * S
    k, r, s = np.unravel_index(score.argmin(), score.shape)
    med, far = 32 * S, 32 * S
    if h1 >= 4:
        errM = up(ac + 8 * K + up(26 * D[:, -1, 0], CENTER * CENTER), 8 * COARSE**2)
        med = (core[:, -1, :: Q // COARSE] - M - errM[:, None]).min()
    if h1 >= 32:
        errF = up(ac + up(26 * D[:, -1, 0], CENTER * CENTER), 8 * Q**2)
        far = (
            np.minimum(core[:, -1, :-1], core[:, -1, 1:])
            - oscillatory()[None, :]
            - 6 * excess[:, None]
            - errF[:, None]
        ).min()
    print(
        "Widths",
        h0,
        h1 if h1 < H else "and up",
        "large",
        big.min(),
        "central",
        score.min(),
        "at",
        k,
        xs[r],
        ys[s],
        "medium",
        med,
        "far",
        far,
        "excess mass",
        excess.max(),
        flush=True,
    )
    return min(map(int, (big.min(), score.min(), med, far)))


def main():
    tail()
    print("Scales", Q, ZQ, P, H, U, "using", DOT, flush=True)
    tabs = weights()
    parts = common(tabs)
    print("Common integrals ready", flush=True)
    groups = [
        (2, 2),
        (3, 3),
        (4, 4),
        (5, 5),
        (6, 6),
        (7, 7),
        (8, 8),
        (9, 10),
        (11, 13),
        (14, 20),
        (21, 31),
        (32, H),
    ]
    margins = [certify(tabs, parts, *g) for g in groups]
    print("Minimum score at scale", S, min(margins))
    assert min(margins) > 0


if __name__ == "__main__":
    main()
