"""Endpoint heat bounds for the square lattice, 2 <= p <= 6.
All comparisons include the full t and angle intervals. Requires python-flint.
"""

from flint import arb as R, arb_mat, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
ctx.prec = 130
PI = R.pi()
Q = 40
STEP = 128
START, CUT, STOP = STEP // 32, 7 * STEP // 4, 32 * STEP
angles = [(PI * i / Q, PI * (i + 1) / Q) for i in range(Q)]


def small_d(a, b, l, h):
    """Upper bound on c-b by Poisson images, dropping the common sqrt(pi/t)."""
    out = R(0)
    for j in range(1, 5):
        v = 2 * j * PI
        lead = (-((v - h) ** 2) / (4 * b)).exp()
        u = ((v + h) / (2 * a)) ** 2 * lead
        if l > 0:
            w = (lead + (-((v + l) ** 2) / (4 * b)).exp() - 2 * (-(v**2) / (4 * a)).exp()) / l**2
            if w < u:
                u = w
        assert u >= 0
        out += u
    return (PI / a).sqrt() * out + R("1e-38")


def c(a, l):
    if l > 0:
        return (PI / a).sqrt() * (1 - (-l * l / (4 * a)).exp()) / l**2
    return (PI / a).sqrt() / (4 * a)


def tables(start, end):
    C, D = [], []
    for i in range(start, end):
        a, b = R(i) / STEP, R(i + 1) / STEP
        C.append([c(a, l) for l, h in angles])
        if end == CUT:
            D.append([small_d(a, b, l, h) for l, h in angles])
        else:
            D.append([2 * (-b).exp() * (1 - h.cos()) / h**2 for l, h in angles])
            assert all(u >= v for u, v in zip(C[-1], D[-1]))
    return C, D


def upper(p, small, large):
    s = R(p) / 2

    def weighted(X, start):
        def weight(i):
            a, b = R(i) / STEP, R(i + 1) / STEP
            v = 16 / a
            cap = 1 - (1 + v) * (-v).exp() if p >= 5 else R(1)
            return (b ** (s - 1)) * cap * s.gamma() / (PI * STEP)

        W = [weight(i) for i in range(start, start + len(X))]
        return arb_mat([[u * w for u in row] for w, row in zip(W, X)]).transpose()

    C, D = small
    M = weighted(C, START) * arb_mat(D)
    F, H = large
    L = weighted(F, CUT) * arb_mat(F) - weighted(H, CUT) * arb_mat(H)
    if p >= 5:
        tail = 128 * R(32) ** (s - 5) / (5 - s)
    else:
        tail = R(32) ** (s - 3) / (3 - s)
    extra = R("1e-23") + s.gamma() * tail / 16
    return max((M[i, j] + M[j, i] + L[i, j] + extra).upper() for i in range(Q) for j in range(Q))


def run():
    t = R(1) / 32
    # Small-time integral and n >= 5 Poisson tail, including both signs.
    assert 1000 * t ** (-4) * (-(PI**2) / (4 * t)).exp() < R("1e-24")
    assert 2 * (PI / t).sqrt() * (11 * PI / (2 * t)) ** 2 * (-((9 * PI) ** 2) / 7).exp() < R(
        "1e-38"
    )
    small, large = tables(START, CUT), tables(CUT, STOP)
    for p, cap in [(2, "0.0081"), (3, "0.012"), (4, "0.028"), (5, "0.054"), (6, "0.185")]:
        v = upper(p, small, large)
        assert v < R(cap)
        print("Heat loss at p =", p, "upper bound", v, "<", cap)


if __name__ == "__main__":
    run()
