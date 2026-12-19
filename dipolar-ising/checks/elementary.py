"""Check the numerical inequalities in the dipolar ground-state paper with integers.

Run python3 -I -S -B dipolar-ising/checks/elementary.py with assertions enabled.
The analytic reduction is in the paper.
"""

from fractions import Fraction as F
from math import isqrt, comb, factorial
from functools import lru_cache
from itertools import product
from struct import pack, unpack

if not __debug__:
    raise SystemExit("Run without -O or -OO. All checks require assertions.")


def ceildiv(a, b):
    assert b > 0
    return -(-a // b)


P = 10**48


class I:
    """[x-r,x+r] / P, with integer centre and error radius."""

    __slots__ = ("x", "r")

    def __init__(self, x, r=0):
        self.x = x
        self.r = r

    def __neg__(self):
        return I(-self.x, self.r)

    def __add__(self, b):
        if type(b) is int:
            return I(self.x + P * b, self.r)
        return I(self.x + b.x, self.r + b.r)

    __radd__ = __add__

    def __sub__(self, b):
        return self + -b

    def __rsub__(self, b):
        return b + -self

    def __mul__(self, b):
        if type(b) is int:
            return I(self.x * b, self.r * abs(b))
        return I(self.x * b.x // P, 2 + (abs(self.x) * b.r + abs(b.x) * self.r + self.r * b.r) // P)

    __rmul__ = __mul__

    def __truediv__(self, b):
        if type(b) is int:
            assert b > 0
            return I(self.x // b, 2 + self.r // b)
        assert b.x > b.r
        q = self.x * P // b.x
        return I(q, 2 + (P * self.r + (abs(q) + 1) * b.r) // (b.x - b.r))

    def down(self, scale):
        return (self.x - self.r) * scale // P

    def up(self, scale):
        return ceildiv((self.x + self.r) * scale, P)

    def low(self):
        return F(self.x - self.r, P)

    def high(self):
        return F(self.x + self.r, P)


def ratio(a, b):
    assert b > 0
    return I(P * a // b, 1)


def from_rat(a):
    return ratio(a.numerator, a.denominator)


def root(n):
    return I(isqrt(n * P * P), 1)


def atan_inv(q):
    # Alternating series for arctan(1/q).
    a = sum(F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(38))
    assert (2 * 38 + 1) * q ** (2 * 38 + 1) > P
    return from_rat(a) + I(0, 1)


pi = 16 * atan_inv(5) - 4 * atan_inv(239)
assert F("3.14159") < pi.low() < pi.high() < F("3.14160")
assert sum(F(6**n, factorial(n)) for n in range(18)) > 400
assert sum(F(3**n, factorial(n)) for n in range(10)) > 20


def first_crossing():
    # Sections 4-5. Direct transverse sums with alternating or integral tails.
    M = 20000
    N = 12
    minus = [I(0)]
    plus = [I(0)]
    for n in range(1, N + 1):
        odd = even = 0
        for k in range(1, M + 1):
            t = k * k + n * n
            val = isqrt(P * P // (t**3))
            if k % 2:
                odd += val
            else:
                even += val
        err = ceildiv(2 * P, M**3)
        minus.append(ratio(1, n**3) + I(2 * (even - odd), 2 * M + err))
        tail = 2 * (1 - I(M * P) / root(M * M + n * n)) / (n * n)
        plus.append(ratio(1, n**3) + I(2 * (even + odd), 2 * M + err) + tail - ratio(2, n * n))

    def total(v, w):
        # Each nonzero transverse sum has ratio <= exp(-pi) < 1/20.
        # The weights in this function are bounded by 2 n^6.
        ratio6 = F((N + 2) ** 6, 20 * (N + 1) ** 6)
        bound = 2 * (N + 1) ** 6 * (v[-1].x + v[-1].r) / F(20) / (1 - ratio6)
        assert 0 < bound and ratio6 < 1
        return sum(v[n] * w(n) for n in range(1, N + 1)) + I(0, 1 + int(bound))

    j = total(minus, lambda n: n)
    d1 = total(minus, lambda n: n % 2)
    lp = 2 * total(minus, lambda n: n * n)
    lpp = 4 * total(minus, lambda n: (-1) ** n * (n**4 - n * n)) / 3
    s1 = pi * pi / 8 + total(plus, lambda n: (1, 0, -1, 0)[n % 4] - (-1) ** n)
    rp = pi + 2 * total(plus, lambda n: n * (0, 1, 0, -1)[n % 4])
    r3 = (
        ratio(16, 45)
        + 4 * total(plus, lambda n: (-1) ** (n + 1) * n * n * (n * n - 1) * (n * n - 4)) / 45
    )
    c = 2 * (rp - 2 * s1)
    assert j.high() < s1.low() < s1.high() < F("1.259")
    assert c.low() > F("1.348") and r3.low() > F("0.35")
    assert (2 * s1 - 3 * c / 2 - lp).low() + F(1, 2) > F("0.087")

    # Lower bound for 8 gamma. Drop 0<t<1/4, square the first ten
    # derivative terms on the rest, and deduct the omitted cross term.
    spi = I(isqrt(pi.x * P), 2 + pi.r)

    @lru_cache(None)
    def half_integral(a):
        # Integral sqrt(t) exp(-a*t) dt from 1/4 to infinity.
        term = F(1)
        val = F(0)
        for k in range(221):
            val += term / (4 * (2 * k + 3))
            term *= -F(a, 4 * (k + 1))
        assert abs(term) * P < 1 and a <= 200
        return spi / (2 * a * root(a)) - from_rat(val) + I(0, 1)

    val = sum(
        4 * (-1) ** (n + m) * (n * m) ** 2 * half_integral(n * n + m * m)
        for n in range(1, 11)
        for m in range(1, 11)
    )
    err = 4 * 770 * 121 * F(1, 2**30) * (F(1, 242) + F(1, 121**2))
    eight = (val.low() - err) * 2 / spi.high()
    assert 2 * eight - lpp.high() > F(".850")
    plateau = eight - 4 * (j - d1).high()
    assert plateau > F(".4177")
    # Appendix F. Auxiliary critical stability constants.
    d2 = total(minus, lambda n: min(n % 4, (-n) % 4))
    assert 2 * (j - d1).low() > F(".025") and j.high() < F(".441")
    assert (2 * (j - 2 * d1 + d2)).high() < F(".051") and eight / 8 > F(".0585")
    assert sum(F(314, 100) ** n / factorial(n) for n in range(13)) > 22
    assert 4 * F(".441") * 6 / 22**2 < F(".022")
    assert F(".0585") - F(".051") / 4 > F(".051") / 4
    print(
        "First crossing passed. Field allowance exceeds", plateau * 10**8 // 1, "/ 10^8", flush=True
    )


def mixed():
    # Sections 11-12. All Taylor coefficients divided by R and multiplied
    # by (4 R^2)^degree are integers. Keep only upper endpoints throughout.
    N = 12
    K = 104
    L = 500
    d = (K - 4) // 2
    a = [[0] * (d + 1) for i in range(d + 1)]
    far = 0
    for m, n in product(range(L + 1), repeat=2):
        if m == 0 and n == 0:
            continue
        r = m * m + n * n
        w = (1 + (m != 0)) * (1 + (n != 0))
        lo = isqrt(r * P * P)
        if max(m, n) > N:
            z = w * (2 * r * r - 15 * m * m * n * n)
            far += ceildiv(z * P * P, r**3 * (lo + (z < 0)))
            continue
        p = 4 * r
        power = [p**i for i in range(K + 1)]
        c = [[0] * (K + 1 - j) for j in range(K + 1)]
        c[0][0] = 1

        def div(v, h):
            t, rem = divmod(v, h)
            assert rem == 0
            return t

        for j in range(K):
            v = (1 - 2 * j) * n * c[j][0]
            if j > 0:
                v += (2 - j) * p * c[j - 1][0]
            c[j + 1][0] = div(4 * v, j + 1)
        for j in range(K):
            for i in range(K - j):
                v = (1 - 2 * i) * m * c[j][i]
                if i > 0:
                    v += (2 - i) * p * c[j][i - 1]
                if j > 0:
                    v -= 2 * n * (i + 1) * c[j - 1][i + 1]
                if j > 1:
                    v -= p * (i + 1) * c[j - 2][i + 1]
                c[j][i + 1] = div(4 * v, i + 1)
        for i in range(d + 1):
            for j in range(d + 1 - i):
                z = 4 * w * c[2 * i + 2][2 * j + 2]
                a[i][j] += ceildiv(z * (lo + (z > 0)), power[2 * i + 2 * j + 4] << (2 * i + 2 * j))
    # Apply the positive Bernstein conversion twice, always rounding up.
    den = [comb(d, j) for j in range(d + 1)]

    def transform(row):
        return [
            sum(ceildiv(row[j] * comb(k, j), den[j]) for j in range(k + 1)) for k in range(d + 1)
        ]

    near = max(max(transform(col)) for col in zip(*map(transform, a)))
    z = F(71, 100)
    t = F(2 * N - 1, 2)
    tail = ((2 * N + 1) ** 2 - 1) * 4 * (K + 1) ** 4 * z ** (K - 3) / (1 - z * F(K + 2, K + 1) ** 4)
    cap = F(near + far, P) + tail + F(16, L) + F(62, 3) * (1 / (3 * t**3) + 1 / (8 * t**4))
    norm = cap / (32 * pi.low() ** 2)
    assert norm < F("0.021829") < F(".022")
    print("Reciprocal lattice coefficient below", 1 + norm * 10**10 // 1, "/ 10^10", flush=True)


def step(angle):
    assert 0 < angle.low() < angle.high() < 2
    t = -angle * angle

    def series(e):
        term = I(P) if e == 0 else angle
        out = term
        for i in range(2 + e, 66 + e, 2):
            term = term * t / ((i - 1) * i)
            out = out + term
        assert P * 2 ** (66 + e) < factorial(66 + e)
        return out + I(0, 1)

    c = series(0)
    s = series(1)
    return c.x, s.x, 3 * (c.r + s.r) + 2


def circle(angle, count):
    a, b, cost = step(angle)
    c, s = P, 0
    cs = []
    ss = []
    for _ in range(count):
        cs.append(c)
        ss.append(s)
        c, s = (a * c - b * s) // P, (a * s + b * c) // P
    assert cost * count < P
    return cs, ss, cost * count


@lru_cache(maxsize=3)
def roots(j):
    return circle(pi / j, 2 * j)


def hermite(h):
    # No beta integrals. Take partial fractions of the interpolation
    # polynomial divided by its node polynomial at the *physical* roots.
    p = 2 * h + 1
    intercept = pi * pi / 2
    b = [0] * p
    err = 1
    for j in (h, h + 1):
        l = p - j
        co, si, rad = roots(j)
        for v in range(1, j, 2):
            c = I(co[v], rad)
            s = I(si[v], rad)
            t = (j - v) * pi / j
            den = j * j * (1 - c)
            e = t * t / den
            d = 2 * t / den - (l * (j - l)) * (1 + c) * e / s
            intercept = intercept - 4 * (s * d + e) / (1 - c)
            # Each L is at most p. Sines and cosines have absolute value <=1.
            err += d.r + p * e.r + ceildiv((abs(d.x) + p * abs(e.x)) * rad, P)
            dx = d.x
            ex = e.x
            for L in range(1, p):
                u = (v * L) % (2 * j)
                b[L] += dx * si[u] - L * ex * co[u]
    B = [I(0)] + [I(x // P, err) for x in b[1:]]
    H = [I(0)] + [B[p - n] + 2 * B[max(h - n, 0)] + 2 * B[max(h + 1 - n, 0)] for n in range(1, p)]
    d0 = intercept * p / 2
    assert all(w.x > w.r for w in H[1:])
    assert max(w.r for w in H) * 10**25 < P and d0.r * 10**25 < P
    return H, d0


def weights(h):
    p = 2 * h + 1
    m = F(p, 2)
    H, d0 = hermite(h)
    T = F(40 * 400, 399 * 400 ** (h + 1))
    assert m * (2 * h + 6) * T < F(".00002") and 6 * m * T < F(".00001")
    assert 30 * p * p * 40 < F(".000001") * 400**p
    assert F("2.60002") < d0.low() and d0.high() < F("2.67998")
    assert (sum(H[h + 1 :]).high() + T) * m < F(".335")
    assert (1 + sum(n * n * H[n] for n in range(1, p))).high() < F("2.5") * m
    removed = [I(0) for _ in range(h + 1)]
    sides = []
    for n in range(h + 1, p):
        b = h - (2 * h - n) // 4
        a = n - b
        assert 1 <= a <= b <= h and a + b == n
        removed[a] = removed[a] + H[n]
        removed[b] = removed[b] + H[n]
        sides.append((2 * a, 2 * b, 2 * n))
    slack = I(0)
    for j in range(h, 1, -1):
        slack = slack + H[j] - removed[j]
        assert slack.low() > 2 * T
    axis = [w * p / 2 for w in H]
    if h < 256:
        return axis, d0, p, sides, axis[h + 1 :]
    # Reference sum at m=513/2. Use the elementary sine formula for b.
    assert h == 256
    co, si, rad = roots(p)

    def reference(j):
        u = ratio(2 * j, p)
        s = I(si[2 * j], rad)
        c = I(co[2 * j], rad)
        z = pi * ((1 - 3 * u * u) * s - pi * u * (1 - u * u) * c) / (3 * s * s)
        return 2 * z / p

    mass = [reference(j) for j in range(h, 0, -1)]
    assert all(w.x > w.r for w in mass) and sum(mass).high() < F(".335")
    sides = [(2 * p - 3 * j, 2 * p - j, 4 * p - 4 * j) for j in range(h, 0, -1)]
    return axis, ratio(8, 3), 2 * p, sides, mass


S = 10**9
Q = 34
left = Q // 2
right = 8 * Q
top = 7 * Q // 2


def trig(den):
    # Delta table for k/(den*Q). Rotation errors accumulate linearly.
    a, b, cost = step(ratio(1, Q * den))
    last = right * 2 * den
    err = last * cost
    assert err * S * 2 < P
    c, s = P, 0
    table = [0]
    for _ in range(last):
        c, s = (a * c - b * s) // P, (a * s + b * c) // P
        table.append((P - c - err) * S // P)
    assert min(table) >= 0 and max(table) <= 2 * S
    # The table plus two is an upper bound even at index zero.
    return table


def make_axis(masses, p, den, table, discount):
    freq = [2 * n * (den // p) for n in range(1, p)]
    z = [v.down(S) for v in masses[1:]]
    assert len(z) == len(freq) and min(z) >= 0
    base = S // p - discount
    out = [base + sum(w * n * n for n, w in zip(freq, z)) // (2 * den * den)]
    for i in range(1, right + 1):
        v = sum(w * table[i * n] for n, w in zip(freq, z))
        out.append(base + (v * Q * Q) // (S * i * i))
    return out


def triangle_lines(sides, mass, den, table):
    # Pack the y columns as digits in base 2^64. A positive dot product
    # cannot carry because every digit is bounded by the all-two dot product.
    fmt = "<" + str(top + 1) + "Q"

    def vector(n, w):
        v = [ceildiv(w * n * n, 2 * den * den)]
        for j in range(1, top + 1):
            v.append(ceildiv(w * (table[n * j] + 2) * Q * Q, S * j * j))
        return int.from_bytes(pack(fmt, *v), "little"), max(v)

    by_x = {}
    maximum = 0
    for (a, b, n), z in zip(sides, mass):
        assert a + b == n and 0 < a <= b <= den and n <= 2 * den
        for i, j in [(a, n), (b, b), (n, a)]:
            v, cap = vector(j, z.up(S))
            by_x[i] = by_x.get(i, 0) + v
            maximum += cap
    assert (2 * S + 2) * maximum < 2**64

    def values(i):
        if i is None:
            val = 2 * S * sum(by_x.values())
        else:
            val = sum(v * (table[n * i] + 2) for n, v in by_x.items())
        return unpack(fmt, val.to_bytes(8 * (top + 1), "little"))

    return values


@lru_cache(None)
def radial(i):
    return [
        ceildiv((pi.x + pi.r) * S * Q, i * P + isqrt((i * i + j * j) * P * P))
        for j in range(top + 1)
    ]


def certify(h):
    p = 2 * h + 1
    axis, d0, den, sides, mass = weights(h)
    table = trig(den)
    if h < 256:
        disc, extra, intercept = 1000, 10000, 20000
    else:
        disc, extra, intercept = 300000, 9000000, 40000
    A = make_axis(axis, p, den, table, disc)
    lines = triangle_lines(sides, mass, den, table)

    def row(i, far=False):
        D = d0.down(S) - intercept - ceildiv(i * (pi.x + pi.r) * S, Q * P) + i * i * A[i] // (Q * Q)
        line = lines(None if far else i)
        corr = ceildiv(22 * S * 8 * i * i, 1000 * Q * Q * p**3)
        B = [y - r - extra - corr - ceildiv(t, S) for y, r, t in zip(A, radial(i), line)]
        return D, B

    far = S
    if h >= 3:
        far = min(row(right, True)[1]) - ceildiv(6 * S, 8 * Q * Q)
        assert far > S // 100, (h, far)
    error_d = ceildiv(3 * S, 8 * Q * Q)
    prev, A0 = row(left)
    score = S
    for i in range(left, right):
        cur, A1 = row(i + 1)
        err = ceildiv((6 + 2 * ceildiv(4 * Q**3, i**3)) * S, 8 * Q * Q)
        for j in range(min(top, i + 2)):
            b0 = min(A0[j], A0[j + 1]) - err
            b1 = min(A1[j], A1[j + 1]) - err
            t = (j + 1) ** 2
            d = min(prev + b0 * t // (Q * Q), cur + b1 * t // (Q * Q)) - error_d
            score = min(score, max(min(b0, b1), d))
        prev, A0 = cur, A1
    assert score > S // 100, (h, score)
    return score, far


def widths():
    weakest = (S, None)
    far = (S, None)
    for h in range(2, 257):
        a, b = certify(h)
        if h in (2, 3, 4, 5, 6, 7, 8, 16, 32, 64, 96, 128, 160, 192, 224, 255, 256):
            print(
                "Width",
                h,
                "and above" if h == 256 else "",
                a,
                "far",
                b if h > 2 else "empty",
                flush=True,
            )
        weakest = min(weakest, (a, h))
        if h > 2:
            far = min(far, (b, h))
    print("Cell margins in billionths and width", weakest, far, flush=True)


def constants():
    # Sections 9, 10 and 13-18. The short polynomial in Section 13 is
    # enclosed on subintervals, independently of its Bernstein expansion.
    lo = pi.low()
    hi = pi.high()
    a = F(1, 500)
    m = F(513, 2)
    tau = 1 / (2 * m)
    assert tau < a and 16 * a < F(1, 20)
    t = F(1, 20)
    assert 1 / (
        (1 + t**2 / 6 / (1 - t**2 / 20)) * (1 + t**2 / 4 / (1 - t**2 / 12)) ** 2
    ) > F(".998")
    moments = (
        lo**2 / 18 - F(1, 3),
        7 * lo**4 / 1080 - hi**2 / 18,
        31 * lo**6 / 45360 - 7 * hi**4 / 1080,
    )
    assert hi**2 / 18 - F(1, 3) < F(".215")
    for k, target in enumerate((F(".214"), F(".082"), F(".025")), 1):
        tail = F(4, 1 << 32) * sum(
            F(16**j, 2 ** (2 * k + 1 - j) * factorial(j)) for j in range(2 * k + 1)
        )
        assert F(".998") * (moments[k - 1] - tail) > target
    assert (F(3, 2) ** 4 + F(9, 2) ** 4) * F(2, 9) ** 3 <= 4 + 6 * F(2, 9)
    assert F(11, 9) ** 4 - 1 >= 1 + F(1, 2) ** 4 and F(4, 3) ** 4 - 1 >= 2
    step = 10000
    for i in range(step // 10, step // 2):
        x = F(i, step)
        y = F(i + 1, step)
        u = min(1, (4 * y + a) / 3)
        v = min(1, 4 * y + a)
        b, c, d = [(1 + x) ** n - 1 + 4 * x**n - u**n - v**n for n in (2, 4, 6)]
        assert c > 0 and d > 0
        assert min(214 * b, 215 * b) + 82 * c + 25 * d > 16
    assert 4 * (8 / F(".99") ** 2 + 1 / F(".99")) < 40
    assert m * (2 * 256 + 6) * F(40 * 400, 399 * 400**257) < F(1, 10**100)
    assert F(400, 27) + 4 + 9 + F(9, 2) + 2 < 35
    assert F(35, 2) + F(33, 4) / (1 - tau) ** 2 < 26
    assert (26 + F(64, 6)) * tau**2 < F(".00014") and 8 * tau**2 + F(1, 10**100) < F(".00004")
    assert F(".00028") + F(".000001") < F(".0003")
    x = 8
    mid = (72 + 16 * (F(17, 8) * x + 6) + F(53, 32) * x * x + F(37, 8) * x + F(13, 4)) / (
        24 * m * m
    )
    rnd = (F(5, 2) * x + 4) * (F(1, 3) + 1 / m) / (4 * m)
    assert mid < F(".00038") and mid + F(3, 4) / m**2 < F(".0004")
    assert rnd + mid + 6 * F(1, 10**100) < F(".0083")
    assert F(".0083") + F(".0004") < F(".009")
    m = F(5, 2)
    r = F("1.41422")
    assert r * r > 2
    assert F("2.6") - hi * r / 2 - F(".001") / 2 - (F(".335") * 12 + F(".022") / m**3) / 16 > F(
        ".1"
    )
    assert lo * F("3.5") * (2 - r) - F(".022") * F("3.5") ** 4 / m**3 - F("2.68") - 9 * F(
        ".335"
    ) > F(".4")
    assert F("2.5") + 2 * F(".0003") < 3
    assert F(5, 6) + F(".335") * (F(9, 2) + 3) + 2 * F(".022") / m**3 < 6
    assert F(5, 6) + 3 * F(".335") + hi / 8**3 < 6
    assert F("1.348") - F(2, 3) > 2 * F(".34") and F(".038") > 16 * F(".0023")
    assert F(".087") > F(9, 4) * F(".038") + F(".001")
    assert F(".850") - F(5, 6) > F(".016")

    # Field filter and uniform mixed-difference penalty.
    def cosh_bound(x):
        return sum(x ** (2 * j) / factorial(2 * j) for j in range(7)) + x**14 / factorial(14) / (
            1 - x * x / (15 * 16)
        )

    assert (cosh_bound(F(1)) + cosh_bound(F(1, 5))) ** 2 < 7
    assert cosh_bound(1 / m) - 1 < 1 / m**2
    assert 1 - F(9, 10) ** 2 / 6 >= F(".865") and 84 * (1 + F(36, 2)) < 1600
    for x, u in ((6, 2 / F(".865")), (8, hi)):
        assert 84 * (1 + F(x * x, 2)) * (u / (x - F("3.5"))) ** 2 < 1400
    assert 2 / (800 * m**3) < F(".0023")
    assert lo * (2 - r) - F(".022") * hi**3 > F("1.15")
    assert F(".07") * (F("5.695") + F(".4")) / F("1.15") < F(".4")
    assert F(".01") * m / F("3.5") ** 2 > F(".002")
    print("Uniform constants, axial weights at large widths and field bounds passed.", flush=True)


def local_checks():
    # Both signs of the mixed difference. Each tuple is a,b,c,d read by row.
    for a, b, c, d in product((1, -1), repeat=4):
        x = (a * b + c * d) // 2
        y = (a * c + b * d) // 2
        p = a + b + c + d
        z = a - b - c + d
        r = a * d - b * c
        assert p * p == 4 + 4 * (x + y) + 2 * (a * d + b * c)
        assert z * z == 4 - 4 * (x + y) + 2 * (a * d + b * c)
        assert p * z == 2 * r
        assert (a * b * c * d == -1) == (p * p == 4) == (z * z == 4)
        if a * b * c * d == -1:
            assert x == y == 0 and abs(r) == 2
        else:
            assert r == 0
        if p * p == 16:
            assert y == 1
        if z * z == 16:
            assert x == -1
        assert a * b * c * (a * b * c * d) == d
        # Compare the two exchange decompositions as *linear forms* in
        # mean exchange t, half difference g, and diagonal strengths u,v.
        for t, g, u, v in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)):
            e = -(t + g) * x - (t - g) * y + u * a * d + v * b * c
            k = u + v
            rest = 2 * (u - v) * r - 4 * (k + 2 * g)
            assert 4 * e == -4 * (t + g + k) * (x + y) + k * p * p + rest + 8 * g * (1 + y)
            assert 4 * e == -4 * (t - g - k) * (x + y) + k * z * z + rest + 8 * g * (1 - x)
    # At s_1 the normalized nearest-neighbour overlap is n/2.
    for n in range(-2, 3):
        clip = max(0, min(n, 1))
        assert max(2 * abs(n - clip), -2 * n, 2 * n - 2) <= n * (n - 1)
    for signs in product((1, -1), repeat=4):
        for weights4 in product((1, 3), repeat=4):
            assert sum(signs) * sum(a * b for a, b in zip(signs, weights4)) >= 0
    print("All local plaquette, clipping and anisotropic exchange checks passed.", flush=True)


if __name__ == "__main__":
    local_checks()
    first_crossing()
    mixed()
    constants()
    widths()
    print("All elementary certificate checks passed.")
