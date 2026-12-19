"""Uniform residual certificate for all h >= 2 and all real 3 <= p <= 6.
Arb enclosures and fixed-point integer arrays. Run with assertions enabled.
For the mathematical inequalities, see the inverse-power extension.
"""

from flint import arb as R, arb_mat, ctx
import numpy as np
from math import factorial
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
ctx.prec = 128
S = 10**8
Q = 48  # frequency cells per unit
ZQ = 2 * Q  # z cells per unit
KM = 512  # convex interpolation of the triangle mass density
SUB = 2048  # trig table per unit
P = 10  # p mesh per unit
H = 128  # first width using a continuum triangle bound
U = 512  # u cells for the continuum bound
I = np.int64
PI = R.pi()
Z = [R(i) / ZQ for i in range(20 * ZQ + 1)]
xs = np.arange(3 * Q // 8, 8 * Q + 1, dtype=I)
ys = np.arange(7 * Q // 2 + 1, dtype=I)
X = [R(int(i)) / Q for i in xs]
Y = [R(int(i)) / Q for i in ys]
powers = [3 + R(i) / P for i in range(3 * P + 1)]
NP = len(powers)
assert Q % 8 == 0 and ZQ % Q == 0 and ZQ <= 128 and Q <= 64
assert P % 2 == 0 and P >= 10 and U <= 512 and H >= 64 and H <= 256 and KM <= 1024
assert 200 * S**2 < 2**62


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


def weight_tables():
    """Exact left and right moments against linear chords, with p-slab corrections."""
    positive, negative, lower_flat, upper_flat = [], [], [], []
    factors = [R(0)] + [
        (-max(abs((l / 2).log()), abs((r / 2).log())) ** 2 / (8 * P**2)).exp()
        for l, r in zip(Z[1:-1], Z[2:])
    ]
    for p in powers:
        a = p - 3
        low, high = [R(0)] * len(Z), [R(0)] * len(Z)
        L, U1 = [], []
        cons = 2 ** (-a)
        for k, (l, r) in enumerate(zip(Z[:-1], Z[1:])):

            def moment(n):
                t = a + 1 + n
                return cons * (r**t - (l**t if k else 0)) / t

            f0, f2, f3 = moment(0), moment(2), moment(3)
            left, right = ZQ * (r * f2 - f3), ZQ * (f3 - l * f2)
            assert left > 0 and right > 0
            for j, v in [(k, left), (k + 1, right)]:
                high[j] += v
                low[j] += v * factors[k]
            L.append(f0 * factors[k])
            U1.append(f0)
        positive.append(low)
        negative.append(high)
        lower_flat.append(L)
        upper_flat.append(U1)
    return arb_mat(positive), arb_mat(negative), arb_mat(lower_flat), arb_mat(upper_flat)


def err(C):
    return C * (R(8) / ZQ).exp() / (8 * ZQ**2)


def common(tabs):
    low, high, flatL, flatU = tabs
    # D(x,y) upper bounds. Each factor is multiplied by (z^2+1/4)
    # before conversion. Divide the weights by (z^2+1/4)^2.
    weights = np.array(
        [
            [hi(high[i, k] / ((z * z + R(1) / 4) ** 2 * (1 - err(32)))) for k, z in enumerate(Z)]
            for i in range(NP)
        ],
        dtype=I,
    )
    assert weights.min() >= 0 and weights.max() < 32 * S and max(weights.sum(axis=1)) < 32 * S
    wk = np.ascontiguousarray(weights.T)
    zz = np.arange(len(Z), dtype=I) ** 2
    xx = (xs * (ZQ // Q)) ** 2
    yy = (ys * (ZQ // Q)) ** 2
    numer = (zz + ZQ**2 // 4) * S
    den = zz[None, :] + xx[:, None]
    first = up(numer, den)
    assert 0 < first.min() and first.max() <= 2 * S
    costs = np.empty((NP, len(X), len(Y)), dtype=I)
    for i in range(0, len(xx), 8):
        d = den[i : i + 8, None, :] + yy[None, :, None]
        other = up(numer, d)
        assert other.max() <= 2 * S
        pair = up(first[i : i + 8, None, :] * other, S)
        costs[:, i : i + 8, :] = np.moveaxis(up(pair @ wk, S), 2, 0)
    # High-high continuum lower bound at x=y=7/2, decreasing in z.
    t = (R(7) / 2) ** 2
    highM = flatL * arb_mat([[2 * t * t / ((z * z + t) * (z * z + 2 * t))] for z in Z[1:]])
    return costs, arr(highM, lo)[:, 0]


def lower_W(x, t0, t1):
    # t1*x <= 1.6. cos(tau*x) decreases there.
    a, b = x.cos() + (t1 * x).cos(), x.cos() + (t0 * x).cos()
    if a > 0:
        return a * a
    if b < 0:
        return b * b
    return R(0)


def axes(tabs, t0, t1):
    low, high, flatL, flatU = tabs
    W = [(z.cosh() + (z * t1).cosh()) ** 2 for z in Z]
    V = [(z.cosh() + (z * t0).cosh()) ** 2 for z in Z]
    A0, A1 = 2 * (1 + t0**2), 2 * (1 + t1**2)
    # For the A comparison take the numerator at t0 and the subtraction at t1.
    B0 = (5 + 6 * t0**2 + 5 * t0**4) / 12
    bz = [B0] + [(v - 4 - A0 * z * z) / z**4 for v, z in zip(V[1:], Z[1:])]
    by = [B0] + [((y.cos() + (t0 * y).cos()) ** 2 - 4 + A0 * y * y) / y**4 for y in Y[1:]]
    sub = A1 * t1**2 / 3
    assert min(by) - sub > R(".1") and min(bz) > R(".4")
    mat = []
    for y, b in zip(Y, by):
        row = []
        for z, B, w in zip(Z, bz, W):
            N = ((z * z * B + y * y * b) / (z * z + y * y) if z > 0 or y > 0 else B0) - sub
            row.append(N / w)
        mat.append(row)
    AL = arr((low * arb_mat(mat).transpose()) / (1 + err(36)), lo)
    del mat
    den = arb_mat([[1 / ((z * z + x * x) * w) for x in X] for w, z in zip(W, Z)])
    RL = low * den
    JR = high * den
    for j, x in enumerate(X):
        v = lower_W(x, t0, t1) / (1 + err(24))
        for i in range(NP):
            RL[i, j] *= v
    # Curvature upper bounds for A and the integral in R.
    JU = arr(JR / (1 - err(24)), hi)
    AU = arr(high * arb_mat([[(B - sub) / w] for B, w in zip(bz, W)]) / (1 - err(36)), hi)[:, 0]
    # d0 upper, taking the positive numerator at the right endpoint.
    d0 = flatU * arb_mat([[4 * (1 + r * r * t1 * t1 / 3) / v] for r, v in zip(Z[1:], V)])
    return AL, arr(RL, lo), JU, AU, arr(d0, hi)[:, 0] + 1


def corrections(h):
    m = R(2 * h + 1) / 2
    co = []
    endpoint = [R(s) for s in [".012", ".028", ".054", ".185"]]
    for k, p in enumerate(powers):
        i = min(k // P, 2)
        r = p - 3 - i
        c = endpoint[i] ** (1 - r) * endpoint[i + 1] ** r * m ** (p - 6)
        co.append(hi(c))
    return np.array(co, dtype=I)


def density(tabs, t0):
    # K is convex in u. Round up at the tabulation points.
    high = tabs[1]
    us = [R(j) / KM for j in range(KM + 1)]
    table = [[u / 8 for u in us]]
    for z in Z[1:]:
        c = 1 / (2 * z * (z.cosh() + (t0 * z).cosh()) ** 2)
        table.append([c * (z * u).sinh() for u in us])
    mat = arr(high * arb_mat(table) / (1 - err(6)), hi)
    assert mat.min() >= 0 and mat.max() < 3 * S
    return np.column_stack([mat, mat[:, -1]])


def K(dens, nums, den):
    i, j = np.divmod(nums * KM, den)
    assert i.min() >= 0 and i.max() <= KM and den <= 65536
    return up(dens[:, i] * (den - j) + dens[:, i + 1] * j, den)


@lru_cache(None)
def tables():
    tab = [[], [], [], []]
    for j in range(16 * SUB + 1):
        t = R(j) / SUB
        values = (
            1 - t.cos(),
            (1 - t.cos()) / (t * t) if j else R(1) / 2,
            t.sin(),
            t.sin() / t if j else R(1),
        )
        for L, v in zip(tab, values):
            L.append(hi(v))
            assert v.rad() * S < R(".01")
    return tuple(np.array(L + [L[-1]], dtype=I) for L in tab)


def trig(U0, den, coords, F, absolute=False):
    num = coords[:, None] * U0 * SUB
    d = den * Q
    j, r = np.divmod(num, d)
    assert 0 < d < 10**6 and j.min() >= 0 and num.max() <= 16 * SUB * d
    v = (F[j] * (d - r) + F[j + 1] * r) // d
    if absolute:
        v = np.abs(v)
    # Linear interpolation error <= step^2/8, rounding costs <= 3 units.
    assert S < 4 * 8 * SUB**2
    return v + 8


def triangle_row(dens, h):
    large = h == H
    if large:
        # Upper weights on U equal panels in [0,1], by convexity.
        v = K(dens, np.arange(U + 1, dtype=I), U)
        masses = up(v[:, :-1] + v[:, 1:], 2 * U)
        j = 2 * np.arange(U, dtype=I) + 1
        den = 20 * U
        sides = np.column_stack([den - 7 * j, den - 3 * j, 2 * den - 10 * j])
        # Extra radius from rounding of the actual legs, and the panel.
        dr = [
            hi(R(n) / (10 * (2 * H + 1)) + R(s) / (20 * U)) for n, s in [(17, 7), (13, 3), (10, 10)]
        ]
        rx = np.tile(dr, U)
        ry = np.tile(dr[::-1], U)
    else:
        den = 2 * h + 1
        j = np.arange(1, h + 1, dtype=I)
        masses = up(2 * K(dens, 2 * j, den), den)
        b = 2 * (h - ((j - 1) // 3 if h < 32 else (3 * (j - 1) + 2) // 10))
        n = 2 * den - 2 * j
        sides = np.column_stack([n - b, b, n])
    assert np.all(sides[:, 0] + sides[:, 1] == sides[:, 2])
    assert sides.min() > 0 and sides.max() <= 2 * den
    L = sides.flatten()
    V = sides[:, ::-1].flatten()
    delta, g, sn, sinc = tables()
    left = trig(L, den, xs, delta)
    right = up(trig(V, den, ys, g) * V**2, den**2)
    if large:
        # Taylor bounds in the two lengths.
        a = up(xs[:, None] * rx, Q)
        b = up(trig(V, den, ys, sinc, True) * V, den)
        assert 0 < a.min() and a.max() < S and max(ry) < S
        left += up(2 * a * trig(L, den, xs, sn, True) + a * a, 2 * S)
        right += up(2 * ry * b + ry * ry, 2 * S)
    left = np.minimum(left, 2 * S)
    right = np.minimum(right, 2 * S)
    assert min(left.min(), right.min()) >= 0
    # Nonnegative scalar products. Shape = power, x, y.
    assert masses.min() >= 0 and masses.max() < 2 * S and max(masses.sum(axis=1)) < 2 * S
    vals = np.empty((NP, len(X), len(Y)), dtype=I)
    caps = np.empty((NP, len(Y)), dtype=I)
    for k, row in enumerate(masses):
        scaled = up(right * np.repeat(row, 3), S)
        assert max(scaled.sum(axis=1)) < 13 * S
        vals[k] = up(left @ np.ascontiguousarray(scaled.T), S)
        caps[k] = 2 * scaled.sum(axis=1)
    return vals, caps, masses.sum(axis=1)


def triangles(dens, h0, h1):
    best = triangle_row(dens, h0)
    for h in range(h0 + 1, h1 + 1):
        other = triangle_row(dens, h)
        best = tuple(np.maximum(a, b) for a, b in zip(best, other))
    return best


def check(tabs, common_parts, h0, h1):
    t1 = R(1) / (2 * h0 + 1)
    t0 = R(1) / (2 * h1 + 1) if h1 < H else R(0)
    D, HH = common_parts
    A, L, J, AU, d0 = axes(tabs, t0, t1)
    c = corrections(h0)
    T, cap, mass = triangles(density(tabs, t0), h0, h1)
    assert c.min() > 0 and c.max() < S
    assert min(A.min(), L.min(), J.min(), D.min(), HH.min(), T.min()) >= 0
    assert max(J.max(), D.max(), L.max(), A.max(), AU.max(), d0.max(), T.max(), cap.max()) < 100 * S
    assert max(mass) < S
    tail = S // 6250
    small = 2 * L[:, 0] - d0 - up(9 * 3**4 * (mass + tail), 4 * 8**4)
    big = HH - d0 - 9 * (mass + tail) - up(c * 7**4, 16)
    label = (
        str(h0) + " and up" if h1 == H else (str(h0) if h0 == h1 else str(h0) + " to " + str(h1))
    )
    print("Widths", label, "small and large:", small.min(), big.min(), flush=True)
    # Central and far cells
    coef = (-c)[:, None] * xs[None, :] ** 2 // (Q * Q)
    core = A[:, None, :] - D + coef[:, :, None] - S // 1000
    B = core - T
    # Uniform pure derivative bounds, for fixed p-mesh endpoints and fixed widths.
    # J is the integral without W_x. D(x,0) decreases as x increases.
    i = xs[:-1][None, :]
    errL = up(
        5 * J[:, :-1] + up(13 * Q * J[:, :-1], i) + up(24 * Q**2 * J[:, :-1], i * i), 8 * Q**2
    )
    errB = up((3 * AU + 8 * mass + 2 * c)[:, None] + up(26 * Q**2 * D[:, :-1, 0], i * i), 8 * Q**2)
    errF = up((3 * AU + 8 * mass)[:, None] + up(26 * Q**2 * D[:, :, 0], xs * xs), 8 * Q**2)
    branch1, branch2 = [], []
    for j0 in [0, 1]:
        lmin = L[:, j0 : j0 + len(X) - 1] - errL
        for j1 in [0, 1]:
            bmin = B[:, j0 : j0 + len(X) - 1, j1 : j1 + len(Y) - 1] - errB[:, :, None]
            branch1.append(bmin)
            branch2.append(lmin[:, :, None] + bmin * ys[None, None, 1:] ** 2 // (Q * Q))

    def sides(V):
        v = np.minimum.reduce(V)
        return np.minimum(v[:-1], v[1:])

    score = np.maximum(sides(branch1), sides(branch2))
    valid = ys[None, :-1] <= xs[:-1, None] + 1
    score[:, ~valid] = 100 * S
    far = core - cap[:, None, :] - errF[:, :, None]
    fc = np.minimum(far[:-1], far[1:])
    all_s, all_f = [], []
    for k in range(3 * P):
        xend = [8 * Q, 6 * Q, 11 * Q // 2, 5 * Q, 5 * Q, 9 * Q // 2][(2 * k) // P]
        right = xend - xs[0]
        layer = score[k, :right]
        i, j = np.unravel_index(layer.argmin(), layer.shape)
        a = int(layer.min())
        b = int(fc[k, right].min()) if h1 > 2 or xend < 8 * Q else 10 * S
        all_s.append((a, k, int(xs[i]), int(ys[j])))
        all_f.append((b, k))
        assert a > 0 and b > 0, (h0, h1, k, a, b, xs[i], ys[j])
    print(
        "  central (score, p-index, x-index, y-index)",
        min(all_s),
        "far (score, p-index)",
        min(all_f),
        flush=True,
    )
    return min(int(small.min()), int(big.min()), min(all_s)[0], min(all_f)[0])


def tail_bounds():
    def integ(k, b, c):
        c = R(c)
        return (-c * b).exp() * sum(
            factorial(k) * b ** (k - j) / (factorial(k - j) * c ** (j + 1)) for j in range(k + 1)
        )

    total = integ(4, R(20), 1) / 8 + integ(4, 5 * PI, "1.2") / (4 * (1 - 16 * (-6 * PI).exp()))
    loss = integ(6, R(15), 2) / 80
    assert total < R(".00016") and loss < R("1e-8")
    assert 6 * R(".00016") + R("1e-8") < R(".001")
    assert 3 * (5 * PI - R("3.5")) ** 2 > 20**2
    y = R("3.5")
    assert ((1 + y.cos()) ** 2 - 4 + 2 * y * y) / y**4 - R("2.08") / 75 > R(".1")
    print("Omitted mass and axis bounds", total, loss)


def main():
    tail_bounds()
    print("Mesh Q =", Q, "z denominator", ZQ, "p denominator", P, "continuum starts at", H)
    tabs = weight_tables()
    common_parts = common(tabs)
    margins = []
    for group in [(2, 2), (3, 3), (4, 4), (5, 8), (9, H)]:
        margins.append(check(tabs, common_parts, *group))
    print("Minimum score (scale %d)" % S, min(margins))
    assert min(margins) > S * 3 // 1000


if __name__ == "__main__":
    main()
