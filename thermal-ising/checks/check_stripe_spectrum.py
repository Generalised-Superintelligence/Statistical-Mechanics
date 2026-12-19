"""Verify the mixed Fourier bound for h=3,...,79 and heat estimates through h=255.

Rows of each array index the vertical displacement. Columns index the
horizontal displacement. Most tables use thousandths. The last uses ten-thousandths.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from flint import arb as A, ctx

from check_dipolar import coefficients
from check_edge_runs import crossing, edge_sum

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

ctx.dps = 40
PI = A.pi()
S = 10**7
TABLE = [
    (3, [[716, 0], [71, 41]]),
    (4, [[640, 0], [172, 128]]),
    (5, [[600, 214, 82], [224, 36, 21], [48, 48, 0]]),
    (6, [[545, 197, 113], [169, 69, 43], [57, 55, 0], [85, 0, 1]]),
    (8, [[443, 305, 0, 89], [234, 42, 56, 23], [59, 59, 7, 0], [46, 21, 0, 0], [23, 6, 0, 0]]),
    (
        12,
        [
            [541, 212, 56, 29, 41],
            [167, 78, 65, 1, 33],
            [48, 48, 25, 0, 12],
            [31, 31, 6, 6, 0],
            [19, 19, 0, 5, 0],
            [19, 7, 0, 0, 0],
            [13, 0, 0, 0, 0],
        ],
    ),
    (
        17,
        [
            [559, 211, 54, 17, 16],
            [199, 67, 51, 9, 11],
            [47, 47, 22, 19, 12],
            [19, 18, 19, 5, 19],
            [13, 13, 6, 5, 9],
            [11, 11, 8, 0, 0],
            [9, 9, 6, 0, 0],
            [7, 7, 6, 0, 0],
            [5, 5, 0, 0, 0],
            [2, 0, 0, 0, 0],
        ],
    ),
    (
        27,
        [
            [562, 202, 42, 31, 19],
            [190, 62, 51, 10, 21],
            [48, 48, 23, 15, 8],
            [33, 33, 19, 0, 7],
            [11, 11, 11, 8, 10],
            [7, 7, 6, 7, 7],
            [5, 5, 3, 2, 5],
            [4, 4, 4, 2, 4],
            [1, 1, 1, 1, 1],
            [1, 1, 1, 1, 1],
            [10, 10, 10, 3, 4],
        ],
    ),
    (
        50,
        [
            [569, 216, 36, 45, 0, 14],
            [144, 118, 4, 45, 0, 13],
            [45, 45, 22, 19, 0, 13],
            [26, 26, 6, 16, 5, 5],
            [13, 13, 10, 7, 5, 1],
            [13, 13, 3, 7, 3, 0],
            [5, 5, 5, 3, 2, 1],
            [5, 5, 1, 4, 0, 5],
            [3, 3, 3, 3, 0, 0],
            [2, 2, 2, 2, 0, 0],
            [1, 1, 0, 1, 0, 0],
            [3, 3, 0, 0, 3, 0],
            [2, 2, 2, 0, 2, 0],
            [10, 10, 10, 7, 2, 6],
        ],
    ),
    (
        79,
        [
            [5725, 2263, 246, 508, 0, 161],
            [1419, 1287, 0, 491, 0, 111],
            [503, 503, 216, 202, 0, 92],
            [289, 289, 104, 160, 0, 63],
            [142, 142, 132, 38, 63, 6],
            [98, 98, 34, 95, 0, 59],
            [56, 56, 50, 52, 12, 50],
            [39, 39, 29, 33, 23, 39],
            [27, 27, 27, 27, 0, 27],
            [14, 14, 14, 14, 0, 14],
            [11, 11, 0, 8, 11, 11],
            [4, 4, 0, 0, 4, 4],
            [23, 23, 0, 0, 23, 0],
            [4, 4, 0, 0, 4, 0],
            [174, 174, 174, 127, 64, 67],
        ],
    ),
]


def floor(x):
    return int(x.lower().floor().unique_fmpz())


def ceiling(x):
    return -floor(-x)


def up(x):
    return ceiling(S * x)


def down(x):
    return floor(S * x)


def ceil_div(a, b):
    return (a + b - 1) // b


def matrices(h):
    b = np.array(next(rows for hi, rows in TABLE if h <= hi), dtype=np.int64)
    unit = 1000 if h <= 50 else 10000
    c, sides, d0 = coefficients(h)
    p = 2 * h + 1
    m = A(p) / 2
    tau = A(40) * 400 / 399 / 400 ** (h + 1)
    assert 12 * m * tau < A(".00001")
    assert m * 2 * (16 * (p - 1) + 2) * 40 / 400**p < A(".000001")
    assert 1 / m + sum(k * k * c[k] / m for k in range(1, p)) < A("2.5")
    axis = np.array([down(m * v) for v in c[1:]], dtype=np.int64)
    cross = np.zeros((p - 1, p - 1), dtype=np.int64)
    moved = c.copy()
    for a, j, n in sides:
        moved[a] -= c[n]
        moved[j] -= c[n]
        for u, v in [(a, n), (j, j), (n, a)]:
            cross[u - 1, v - 1] += up(m * c[n])
    assert S % (2 * unit) == 0
    assert len(b) <= h and b.shape[1] <= h and b.min() >= 0
    cross[: b.shape[1], : len(b)] += b.T * (p * S // (2 * unit))
    assert axis.min() >= 0 and axis.sum() < 300 * S
    assert cross.min() >= 0 and cross.sum() < 300 * S

    # Set aside rho times the nearest mixed square.
    threshold = {3: 8, 4: 8, 5: 6}.get(h, 4)
    rho = int(b[0, 0] - b[0, 1:].max()) if threshold > 4 else 0
    b[0, 0] -= rho
    w = 2 * b.sum(axis=1) - b.max(axis=1)
    for j in range(len(w), 1, -1):
        allowed = floor(2 * unit * (sum(moved[j : h + 1]) - 2 * tau))
        w[j - 1] = min(w[j - 1], allowed - w[j:].sum())
        assert int(w[j - 1 :].sum()) <= allowed
    assert rho >= 0 and b.min() >= 0 and w.min() >= 0
    score = A(threshold * rho + 4 * int(w @ np.arange(1, len(w) + 1))) / unit
    if h == 3:
        score += 4 * c[4]
    b[0, 0] += rho
    ii = np.arange(1, b.shape[1] + 1) ** 2
    rr = np.arange(1, len(b) + 1) ** 2
    assert A(int(rr @ b @ ii)) / unit / m**3 < 2
    assert A(int((b @ ii).sum() + (rr @ b).sum())) / unit / m < 6
    return axis, cross, down(d0), score


def trig(nmax, h, q):
    """Enclose 1-cos(n*i/(m*q)) via the angle addition identity."""
    base = 512
    unit = A(2) / ((2 * h + 1) * q)

    def pair(k):
        z = k * unit
        c, s = z.cos(), z.sin()
        u, v = down(c), down(s)
        assert c * S < u + 2 and s * S < v + 2 and max(abs(u), abs(v)) <= S + 1
        return u, v

    k = np.arange(nmax + 1, dtype=np.int64)[:, None] * np.arange(1, 2 * h + 1)
    a, b = np.divmod(k, base)
    hi, si = np.array([pair(base * j) for j in range(a.max() + 1)], dtype=np.int64).T
    lo, sl = np.array([pair(j) for j in range(base)], dtype=np.int64).T
    t = S - (hi[a] * lo[b] - si[a] * sl[b]) // S
    # Four factors with error below 2 units each, plus integer division.
    return np.maximum(t - 10, 0), np.minimum(t + 10, 2 * S)


def radial(i, j, q, divided):
    """Verify the proposed integer square roots before using them."""
    scale = 10**5
    assert max(i[-1], j[-1]) <= 15000
    square = (i[:, None] ** 2 + j[None, :] ** 2) * scale**2
    r = np.sqrt(square).astype(np.int64)
    assert r.min() > 1 and r.max() < 2200000000
    assert np.all((r - 1) ** 2 <= square) and np.all((r + 1) ** 2 >= square)
    if divided:
        return ceil_div(up(PI) * q * scale, i[:, None] * scale + r - 1)
    return ceil_div(up(PI) * (r + 1), q * scale)


def lower_bound(h, data, q, divided):
    """Near the axis use B. Away from the axis use the undivided expression."""
    axis, cross, d0, _ = data
    p = 2 * h + 1
    m = A(p) / 2
    end = ceiling(m * PI * q)
    assert 1 <= q <= 192 and end <= 15000
    stop = 7 * q // 2
    start = q // 2 if divided else stop
    i = np.arange(start, end + 1, dtype=np.int64)
    j = np.arange(stop + 1, dtype=np.int64) if divided else i
    lo, hi = trig(end, h, q)
    ax = (lo @ axis) // S + (S * np.arange(end + 1, dtype=np.int64) ** 2) // (p * q * q)
    dx = hi[start:]
    if divided:

        def g(k, r):
            u = A(2 * k) / p
            return u * u * (u * r / (2 * q)).sinc() ** 2 / 2

        gy = [[g(k, r) for k in range(1, p)] for r in range(stop + 1)]
        gy_hi = np.array([[up(v) for v in row] for row in gy], dtype=np.int64)
        gy_lo = np.array([[down(v) for v in row] for row in gy], dtype=np.int64)
        ay = (gy_lo @ axis) // S + S // p - 10
        dy = gy_hi
    else:
        dy = dx
    assert dx.min() >= 0 and dy.min() >= 0 and dy.max() <= 2 * S + 1
    angle = radial(i, j, q, divided)
    # S-scaled products are accumulated as positive int64 sums before rounding.
    xcost = ceil_div(176 * S * i * i, 1000 * q * q * p**3)
    cost = xcost[:, None] if divided else ceil_div(xcost[:, None] * j[None, :] ** 2, q * q)
    if h == 3:
        # Sharper Bernstein certificate for the correction at this width.
        xx = [A(k) / (q * m) for k in i.tolist()]
        yy = [A(k) / (q * m) for k in j.tolist()]
        a = np.array([down(A(".0048") * v**4 / (PI**2 * m)) for v in xx], dtype=np.int64)
        b = np.array(
            [down((v / PI) ** 2 * (1 if divided else (m * v) ** 2)) for v in yy], dtype=np.int64
        )
        cost = cost - (a[:, None] * b[None, :]) // S
    loss = angle + cost + 100
    tx = d0 + ax[i] - 10 - ceil_div(up(PI) * i, q)
    if divided:
        # The two alternatives each hold throughout the cell if they hold
        # at all four vertices after the interpolation deductions.
        valid = j[None, :-1] <= i[1:, None]
        left = i[:-1, None]
        curve = 8 + 2 * ceil_div(4 * q**3, left**3)
        err = ceil_div(curve * S, 8 * q * q)
        err_d = ceil_div(3 * S, 8 * q * q)
    minimum = None
    for weights in (cross, cross.T):
        prod = ceil_div(weights @ np.ascontiguousarray(dy.T), S)
        assert prod.min() >= 0 and prod.sum(axis=0).max() < 700 * S
        charge = ceil_div(dx @ np.ascontiguousarray(prod), S)
        if divided:
            B = ay[None, :] - charge - loss
            min_b = min_e = None
            for di in (0, 1):
                D = tx[di : di + len(i) - 1, None] - err_d
                for dj in (0, 1):
                    b = B[di : di + len(i) - 1, dj : dj + len(j) - 1] - err
                    e = D + (b * j[None, 1:] ** 2) // (q * q)
                    min_b = b if min_b is None else np.minimum(min_b, b)
                    min_e = e if min_e is None else np.minimum(min_e, e)
            floor_grid = np.maximum(min_b, min_e)
            value = int(floor_grid[valid].min())
        else:
            F = d0 + ax[i, None] + ax[j][None, :] - 20 - loss - charge
            value = int(F.min()) - ceil_div(40 * S, 8 * q * q)
        minimum = value if minimum is None else min(minimum, value)
    return minimum


def heat_score(h):
    m = A(2 * h + 1) / 2
    result = A(0)
    for r in range(1, h // 4 + 1):
        w = 4 * (-21 * r * r / (m * m)).exp() / r**2 - A(2) / r**3 - 2 / (A(1 + r * r) ** 3).sqrt()
        assert 0 < w < A(4) / r**2
        result += 4 * r * w
    return result


def assess(h):
    if h < 80:
        data = matrices(h)
        if h == 3:
            q1, q2 = 192, 32
        elif h <= 5:
            q1, q2 = 64, 32
        elif h <= 13:
            q1, q2 = 32, 16
        else:
            q1, q2 = 16, 8
        n = lower_bound(h, data, q1, True)
        f = lower_bound(h, data, q2, False)
        assert min(n, f) > 0, (h, n, f)
        score = data[-1]
    else:
        n = f = S
        score = heat_score(h)
    length = (55 * h + 50) // 100
    u = 4 * (
        crossing(h)
        - PI * PI / 6
        + length * edge_sum(h)
        + A(2).zeta(length)
        - length * A(3).zeta(length)
    )
    assert score > u, (h, score, length, u)
    return h, n, f, down(score - u)


def check_constants():
    from check_dipolar import pure_D

    assert PI.sqrt() / (24 * (A(21) ** 3).sqrt()) < A(".00077")
    assert 64 * A(".00077") < A(".05")
    assert A(8) / (1 + A(4) / 80) - 2 > 4 + A(2) / 9 + A(".67")
    assert 2 * (-A(21) / 16).exp() > A(".5")
    assert (-A(21) * 9 / 80**2).exp() > A(".95")
    assert 1 + A(1) / A(8).sqrt() < A("1.9")
    assert sum(1 / A(i) for i in range(1, 65)) - A(65).log() > A(".56")
    loss = A(21) / 32 * (1 + A(4) / 256)
    assert 16 * (A(4).log() + loss - A(".56")) + 8 * (PI**2 / 6 + 3 / A(8).sqrt()) < 46
    assert pure_D(8) - 2 * A(8).log() + A(40) * 400 / 399**2 - (2 - A(6) / 256) < A(".5")
    assert 2 - 4 * PI**2 / 6 + 4 * A(3) / 256 < -4 and 8 * A(256).log() > 42


def run(jobs):
    check_constants()
    with ProcessPoolExecutor(jobs) as pool:
        rows = list(pool.map(assess, range(3, 256)))
    for which, name in enumerate(["divided grid", "outer grid", "energy margin"], 1):
        row = min(rows, key=lambda x: x[which])
        print(f"Weakest {name} at h={row[0]} has lower bound {row[which]}/{S}")
    print("All finite comparisons through h=255 passed.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=1)
    run(cli.parse_args().jobs)
