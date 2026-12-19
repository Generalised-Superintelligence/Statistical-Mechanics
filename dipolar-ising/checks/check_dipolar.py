"""Ordinary stripes, p=3 on Z^2. Finite certificates and one uniform limiting test.

Run with assertions enabled, python-flint and NumPy. All branch decisions use
outward ball arithmetic, integers or rational arithmetic. See the main proof.
"""

from functools import lru_cache
from math import comb, factorial
import numpy as np
from flint import arb as A, ctx

if not __debug__:
    raise SystemExit("Assertions are required")
ctx.dps = 44
pi = A.pi()
S = 10**8
GRID = 32
SUB = 2048
# The last width also supplies a reference for the infinite family.
REFERENCE = 256


def down(a):
    return int((S * a).lower().floor().unique_fmpz())


def up(a):
    return int((S * a).upper().ceil().unique_fmpz())


@lru_cache(None)
def pure_D(h):
    M = 2 * h
    return 2 * sum(min(i, M - i) * A(2).zeta(A(i) / M) for i in range(1, M)) / (M * M)


def beta_prime(j, x):
    assert abs(x) < j
    return (
        2 ** (j - 1)
        * (j + x).gamma()
        * (j - x).gamma()
        * ((j + x).digamma() - (j - x).digamma())
        / factorial(2 * j - 1)
    )


def coefficients(h):
    """Principal (zero reciprocal frequency) part only."""
    p = 2 * h + 1
    m = A(p) / 2
    N = 1
    while p ** (2 * N) < (N + 1) * 10**12:
        N += 1

    @lru_cache(None)
    def f(j, k):
        return beta_prime(j, A(k) / p)

    def single(l):
        # Alternating Taylor series in (cosh(eps*v)-1)/(1+cosh(v)).
        if l <= 0:
            return A(0)
        b = f(2, 2 * l)
        val = b
        for r in range(1, N):
            # (cosh(w)-1)^r = 2^(-r) sum (-1)^(r+k) binom(2r,r+k) exp(kw).
            val += (
                (r + 1)
                * sum(
                    (-1) ** abs(k) * comb(2 * r, r + k) * f(2 + r, 2 * l + k)
                    for k in range(-r, r + 1)
                )
                / 2**r
            )
        return (val + A(0, (N + 1) * b / p ** (2 * N))) / m**2

    W = [single(l) for l in range(2 * h + 1)]
    c = [A(0)] + [W[p - n] + 2 * W[max(0, h + 1 - n)] + 2 * W[max(0, h - n)] for n in range(1, p)]
    assert all(v > 0 for v in c[1:])
    H = sum(c[h + 1 :])
    tau = A(40) * 400 / 399 / 400 ** (h + 1)
    assert m * (H + tau) < A(".335")
    d0 = m * (2 * (pure_D(h + 1) - pure_D(h)) - 4 * H)
    assert m * (2 * h + 6) * tau < A(".00002")
    assert 6 * m * tau < A(".00001")
    assert 30 * p**2 * A(40) / 400**p < A(".000001")
    d0 += A(0, A(".00002"))
    assert d0 > A("2.6") and d0 < A("2.68")
    moved = c.copy()
    side = []
    for n in range(h + 1, p):
        b = h - (2 * h - n) // 4
        a = n - b
        assert 1 <= a <= b <= h
        moved[a] -= c[n]
        moved[b] -= c[n]
        side.append((a, b, n))
    slack = A(0)
    for n in range(h, 1, -1):
        slack += moved[n]
        assert slack > 2 * tau, (h, n, slack)
    return c, side, d0


def trig_tables():
    # t_j in [0,16]. Both functions are assigned their continuous value at 0.
    delta = []
    kernel = []
    for j in range(16 * SUB + 1):
        t = A(j) / SUB
        d = 1 - t.cos()
        g = d / t**2 if j else A(1) / 2
        assert d.rad() * S < A(".01") and g.rad() * S < A(".01")
        delta.append(up(d))
        kernel.append(down(g))
    return np.array(delta + [delta[-1]], dtype=np.int64), np.array(
        kernel + [kernel[-1]], dtype=np.int64
    )


def sample(U, denominator, table, upper, maxcoord):
    # U / denominator is the vector of scaled frequencies.
    numer = np.arange(maxcoord * GRID + 1, dtype=np.int64)[:, None] * U * SUB
    den = denominator * GRID
    assert 0 < den <= 10**5 and numer.max() <= 16 * SUB * den and numer.min() >= 0
    i, r = np.divmod(numer, den)
    base = (table[i] * (den - r) + table[i + 1] * r) // den
    # Interpolation curvature <=1 for both functions. The table and
    # integer division add at most three units in the last place.
    assert S < 4 * 8 * SUB**2
    return np.maximum(0, base + (8 if upper else -8))


def build(h, tables, wide=False):
    delta, kernel = tables
    p = 2 * h + 1
    m = A(p) / 2
    c, side, d0 = coefficients(h)
    n = np.arange(1, p, dtype=np.int64)
    U = [c[i] * i * i / m for i in range(1, p)]
    assert 1 / m + sum(U) < A("2.5")
    K = sample(2 * n, p, kernel, False, 8)
    V = np.array([down(x) for x in U], dtype=np.int64)
    assert V.min() >= 0 and V.sum() < 3 * S and K.max() < S
    ax = (K @ V) // S + down(1 / (2 * m))
    if not wide:
        ax -= 100  # A_m lower, subtract alias allowance 10^-6
        tri = 2 * np.array(side, dtype=np.int64)
        den = p
        mass = [m * v for v in c[h + 1 :]]
        tolerance = 1000  # P_m alias allowance 10^-5
        min0 = down(d0)
        scale = m
    else:
        assert h == REFERENCE
        ax -= 30000  # comparison via the limiting integral, including aliases
        j = np.arange(h, 0, -1, dtype=np.int64)
        tri = np.column_stack([2 * p - 3 * j, 2 * p - j, 4 * p - 4 * j])
        den = 2 * p
        mass = [beta_prime(2, A(int(i)) / m) / m for i in j]
        tolerance = 900000  # rounding and quadrature, including aliases
        min0 = down(A(8) / 3 - A(".00004"))
        scale = m
    assert (tri[:, 0] + tri[:, 1] == tri[:, 2]).all()
    assert sum(mass) < A(".335")
    X = tri.flatten()
    Y = tri[:, ::-1].flatten()
    assert min(Y) > 0 and max(Y) <= 2 * den
    weights = np.array(
        [up(mass[i // 3] * (A(int(v)) / den) ** 2) for i, v in enumerate(Y)], dtype=np.int64
    )
    Dx = sample(X, den, delta, True, 8)
    Ky = sample(Y, den, kernel, True, 4)[: 7 * GRID // 2 + 1]
    assert weights.min() >= 0 and weights.sum() < 3 * S and Ky.max() < S and Dx.max() < 3 * S
    # All matrix products are nonnegative. These bounds give absolute
    # sums below 10*S^2, well within int64 even before the floor divisions.
    W = (Ky * weights + S - 1) // S
    assert W.sum(axis=1).max() < 3 * S
    cap = 2 * W.sum(axis=1) + tolerance
    prod = (Dx @ np.ascontiguousarray(W.T) + S - 1) // S + tolerance
    return ax, prod, cap, min0, scale


def radial():
    # pi/(x+sqrt(x^2+y^2)) on the nonzero part of the test grid.
    return np.array(
        [
            [up(pi * GRID / (i + A(i * i + j * j).sqrt())) for j in range(7 * GRID // 2 + 1)]
            for i in range(GRID // 2, 8 * GRID + 1)
        ],
        dtype=np.int64,
    )


def certify(h, tables, angle, wide=False):
    ax, prod, cap, min0, m = build(h, tables, wide)
    q = GRID
    left = q // 2
    i = np.arange(left, 8 * q + 1, dtype=np.int64)
    j = np.arange(7 * q // 2 + 1, dtype=np.int64)
    a = ax[left:]
    c = up(A(".022") / m**3)
    xcost = (c * i**2 + q * q - 1) // (q * q)
    D = min0 - (up(pi) * i + q - 1) // q + (a * i**2) // (q * q)
    B = ax[: len(j)] - prod[left:] - angle - xcost[:, None]
    # On each cell either B>.01 or d + (upper y)^2 B>.01.
    # Below x=.5 a direct analytic argument applies. Test every rectangle
    # meeting 0 <= y <= x, including those cut by the diagonal.
    idx = i[:-1, None]
    valid = j[None, :-1] <= idx + 1
    curve = 6 + 2 * ((4 * q**3 + idx**3 - 1) // idx**3)
    err = (curve * S + 8 * q * q - 1) // (8 * q * q)
    errD = (3 * S + 8 * q * q - 1) // (8 * q * q)
    low_b, low_l = [], []
    for u in [0, 1]:
        ds = D[u : u + len(i) - 1, None] - errD
        for v in [0, 1]:
            b = B[u : u + len(i) - 1, v : v + len(j) - 1] - err
            low_b.append(b)
            low_l.append(ds + (b * j[None, 1:] ** 2) // (q * q))
    score = np.maximum(np.minimum.reduce(low_b), np.minimum.reduce(low_l))
    if not (score[valid] > S // 100).all():
        k, l = np.argwhere(valid & (score <= S // 100))[0]
        raise AssertionError(
            (
                h,
                wide,
                (k + left) / q,
                l / q,
                score[k, l],
                min(b[k, l] for b in low_b),
                min(b[k, l] for b in low_l),
            )
        )
    # The far region is empty at h=2. At x>=8 use monotonicity and Delta<=2.
    far = ax[: len(j)] - cap - angle[-1] - xcost[-1]
    if h >= 3:
        assert min(far) > S // 100 + 6 * S // (8 * q * q) + 1, (h, wide, min(far))
    if h >= 80:
        # In the companion finite-excitation argument remove a Gaussian
        # contribution bounded by .00077*x^2*y^2 in scaled coordinates.
        cost = (77 * S * (idx + 1) ** 2 + 100000 * q * q - 1) // (100000 * q * q)
        debit = (cost * j[None, 1:] ** 2 + q * q - 1) // (q * q)
        reserve = np.maximum(np.minimum.reduce(low_b) - cost, np.minimum.reduce(low_l) - debit)
        assert (reserve[valid] > 0).all(), (h, reserve[valid].min())
        assert min(far) > S // 20 + 6 * S // (8 * q * q) + 1
    return int(min(score[valid])), int(min(far)) if h >= 3 else S


def main():
    assert 10 * S**2 < 2**62
    assert A(6).exp() > 400
    assert GRID % 2 == 0
    tables = trig_tables()
    angle = radial()
    records = []
    for h in list(range(2, REFERENCE)) + [REFERENCE]:
        wide = h == REFERENCE
        a, b = certify(h, tables, angle, wide)
        if h in (2, 3, 4, 5, 6, 7, 8, 10, 16, 32, 64, 128, 255, 256):
            print(
                "h=%3d%s   grid score %d   far score %d (units 10^-8)"
                % (h, " and above" if wide else "          ", a, b),
                flush=True,
            )
        records.append((a, b, h))
    print("Weakest grid score:", min(records))
    print("Weakest far score:", min(records, key=lambda r: r[1]))
    print("All ordinary dipolar crossings h>=2 passed.")


if __name__ == "__main__":
    main()
