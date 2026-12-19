"""Arb inequalities for the first ordinary stripe crossing for 2 < p <= 3.

All tests extend continuously to p=2 as inequalities between the indicated
derivatives/energy differences. Absolute summability for the spin theorem
still requires p>2.
"""

from functools import lru_cache
from flint import arb as B, ctx

assert __debug__
ctx.dps = 36
pi = B.pi()
one = B(1)
half = one / 2
alpha = B(19) / 10
poisson_err = B(0, B("1e-40"))
direct_err = B(0, B("3e-19"))


@lru_cache(None)
def cauchy_angles(X):
    k = (2 * X - 1).acos()
    return k, k.sin()


def theta_poisson(t, X):
    if X == 0:
        ang = pi
    elif X == 1:
        ang = B(0)
    else:
        ang, sine = cauchy_angles(X)
        assert sine > one / 3
    root = (pi / t).sqrt()
    total, prime = B(0), B(0)
    for j in range(-3, 4):
        z = ang + 2 * pi * j
        e = (-z * z / (4 * t)).exp()
        total += e
        if X == 0:
            prime += e * (z * z / (2 * t * t) - 1 / t)
        elif X == 1:
            prime += e * (1 / t - z * z / (2 * t * t))
        else:
            prime += e * z / (t * sine)
    return total * root + poisson_err, prime * root + poisson_err


@lru_cache(None)
def chebyshev_data(X):
    # Polynomial evaluation in X, with derivative w.r.t. X.
    y = 2 * X - 1
    c0, c1 = B(1), y
    p0, p1 = B(0), B(2)
    result = [(c1, p1)]
    for _ in range(2, 7):
        c0, c1 = c1, 2 * y * c1 - c0
        p0, p1 = p1, 4 * c0 + 2 * y * p1 - p0
        result.append((c1, p1))
    return tuple(result)


def theta_direct(t, X):
    cs = chebyshev_data(X)
    total, prime = B(1), B(0)
    for n, (c, d) in enumerate(cs, 1):
        e = 2 * (-n * n * t).exp()
        total += e * c
        prime += e * d
    return total + direct_err, prime + direct_err


def cells(max_t=18):
    for first, last, den, fn in [
        (40, 2000, 2000, theta_poisson),
        (2000, 8000, 2000, theta_direct),
        (1600, 400 * max_t, 400, theta_direct),
    ]:
        dt = one / den
        for j in range(first, last):
            t = B((j + half) / den, dt / 2)
            yield t, dt, fn


def combined_at(t, fn):
    U, Up = fn(t, B(1))
    H, Hp = fn(t, half)
    V, Vp = fn(t, B(0))
    D = (V * Up + U * (3 * Hp - 8 * (H - V))) / 2
    # R'(1/2)=∫ U H'_X/2; here H'_X is the derivative in X,
    # which is twice the derivative in the cosine argument.
    # D=L'(0)-4 m+3R'(1/2).
    m = U * (H - V)
    c = U * Hp - 2 * m
    intercept = m - c / 2 - V * Up / 2
    e = (-t).exp()
    A = 8 * V * V * e * e / (1 - e) ** 4
    return D, c, intercept, A


def check_left():
    assert 8 * 49 * B(-49).exp() < B("3e-19")
    bound = (
        4
        * (50 * pi).sqrt()
        * (1 + 50 + 1250 * (9 * pi) ** 2 + 150 * 9 * pi)
        * (-49 * pi * pi / 4).exp()
    )
    assert bound < B("1e-40")
    terms = []
    for t, dt, fn in cells():
        terms.append((t.log(), *(dt * v for v in combined_at(t, fn))))
    b = pi * pi / 16
    tiny = 210 * (50 * b).gamma_upper(B(2)) / b**2
    huge = 96 * (18**2 + 2 * 18 + 2) * B(-18).exp()
    tail = B(0, tiny + huge)
    cols = []
    den = 120
    for j in range(den, 3 * den // 2):
        a = B((j + half) / den, half / den)
        D, C, E, A = B(0), B(0), B(0), B(0)
        for t, d, c, e, w in terms:
            u = ((a - 1) * t).exp()
            D += u * d
            C += u * c
            E += u * e
            A += u * w
        norm = a.gamma()
        d, c, e, w = (D + tail) / norm, (C + tail) / norm, (E + tail) / norm, A / norm
        cols.append((d.upper(), c.lower(), e.lower(), w.lower()))
        assert d < 3 * alpha / 4 and c > alpha / 2 and e > alpha / 4 and w > alpha / 4, (
            a,
            d,
            c,
            e,
            w,
        )
    print("certified left: max D, min c, min m-c/2-L', min A")
    print(max(r[0] for r in cols), *[min(r[j] for r in cols) for j in (1, 2, 3)])


def check_right():
    # For all a in [1,3/2], Gamma(a) <= 1 by log convexity and
    # t^(a-1) >= min(1,sqrt(t)). The heat derivative is nonnegative,
    # so restricting the t integral and applying these replacements is sound.
    qs = [(B(i) / 32, B(i + 1) / 32) for i in range(24)] + [(B(3) / 4, B(1))]
    sums = [B(0) for _ in qs]
    for t, dt, fn in cells(10):
        U, Up = fn(t, B(1))
        w = dt * min(t.sqrt().lower(), B(1)) / 2
        for j, (q, qr) in enumerate(qs):
            Y, Yp = fn(t, q)
            term = (U * Yp - Up * Y) / (1 - q)
            sums[j] += w * max(B(0), term.lower())
    gap = [x - alpha * (qr + one / 4) for x, (q, qr) in zip(sums, qs, strict=True)]
    assert min(gap) > B(".03"), min(gap)
    print("certified right: minimum lower derivative margin", min(gap))


if __name__ == "__main__":
    check_left()
    check_right()
