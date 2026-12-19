"""Arb lower bound on the mixed Fourier residual at s2."""

from flint import arb, arb_mat, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from check_first_stripe import make_line

B = arb
ctx.dps = 40
pi = B.pi()
aliases = make_line(2 * pi)


def tail(power):
    omitted = len(aliases) - 1
    ratio = (-2 * pi).exp() * (B(omitted + 1) / omitted) ** power
    assert ratio < 1
    return (omitted**power * aliases[omitted] / (1 - ratio)).upper()


def dip_line(k):
    difference = pi - k
    return (
        difference * difference / 2
        + sum(aliases[n] * (n * k).cos() for n in range(1, len(aliases) - 1))
        + B(0, tail(0))
    )


def dip_derivative(k):
    return (
        k
        - pi
        - sum(n * aliases[n] * (n * k).sin() for n in range(1, len(aliases) - 1))
        + B(0, tail(1))
    )


def coefficients():
    nodes = [pi / 3, pi / 2, pi]
    rows = [[(n * x).cos() for n in range(5)] for x in nodes]
    rows += [[-n * (n * x).sin() for n in range(5)] for x in nodes[:2]]
    values = [dip_line(x) for x in nodes] + [dip_derivative(x) for x in nodes[:2]]
    w = arb_mat(rows).solve(arb_mat(5, 1, values))
    return [w[i, 0] for i in range(5)]


def delta(n, x):
    return (1 - (n * x).cos()).nonnegative_part()


def divided(n, y):
    base = (B(n) / 2 * y).sinc()
    return (B(n * n) / 2) * (base * base).nonnegative_part()


def run():
    H = coefficients()
    print("H_n", *[x.str(15) for x in H[1:]])
    assert H[2] - H[3] - 2 * H[4] > B(".1981")
    assert H[3] > B(".0902") and H[4] > B(".0303")
    weights = [B(0)] + [x - aliases[n] for n, x in enumerate(H[1:], 1)]
    weights += [-aliases[n] for n in range(5, len(aliases) - 1)]
    rho = dip_line(B(0)) - sum(H)
    assert rho > B("1.07") and rho < B("1.072")
    # For max angle <= 1/5 use the two axial expansions and the
    # elementary mixed-kernel lower bound. This region does not need a grid.
    eta = B("1.8")
    x = y = B(1) / 5
    tail_delta = tail(0)
    tail_second = tail(2)
    assert sum(
        max(-weights[n].lower(), B(0)) * n * n for n in range(1, len(weights))
    ) + tail_second < B(".0001")
    estimate = (
        rho
        - pi * B(2).sqrt() * x
        - B(".0001") * (x * x + y * y) / 2
        - B(".022") * x * x * y * y
        - sum(
            H[n] * sum(i * i * j * j for i, j in template)
            for n, template in ((3, ((1, 3), (2, 2), (3, 1))), (4, ((2, 4), (2, 2), (4, 2))))
        )
        * x
        * x
        * y
        * y
        / 4
        - eta * x * x * y * y / 16
    )
    assert estimate > 0, estimate

    # A direct floor for the positive Hermite integral prevents dependency
    # loss near the contact frequencies in the axial cosine sum.
    integral = B(0)
    for k in range(1, 400):
        t = B(2 * k + 1, 1) / 200
        term = t * t.sinh() / ((1 + (2 * t).cosh()) * (1 + (3 * t).cosh()) * (1 + t.cosh()))
        integral += term.lower() / 100
    assert integral > 0

    def axial(x):
        value = (
            rho
            - pi * x
            + x * x / 2
            + sum(weights[n] * delta(n, x) for n in range(1, len(weights)))
            + B(0, 2 * tail_delta)
        )
        w = (1 + (2 * x).cos()) * (1 + (3 * x).cos())
        return max(B(0), value.lower(), (w * integral).lower())

    def trigs(x):
        return [B(0)] + [delta(n, x).upper() for n in range(1, 5)]

    def axial_divided(y):
        value = (
            B(1) / 2
            + sum(weights[n] * divided(n, y) for n in range(1, len(weights)))
            + B(0, tail_second / 2)
        )
        return value.lower()

    def divided_trigs(y):
        return [B(0)] + [divided(n, y).upper() for n in range(1, 5)]

    # Split only as needed. The diagonal boxes may include y > x without
    # altering the inequality. For a negative bracket use the upper endpoint
    # Y to lower-bound R(x)+y^2 times the bracket.
    count = 0

    def check_cell(a, b, c, d, depth=0):
        nonlocal count
        if b <= B(1) / 5 and d <= B(1) / 5:
            return
        if c > b:
            return
        x = B((a + b) / 2, (b - a) / 2)
        y = B((c + d) / 2, (d - c) / 2)
        if a > 0:
            dx = trigs(x)
            gy = divided_trigs(y)
            tri = H[3] * (dx[1] * gy[3] + dx[2] * gy[2] + dx[3] * gy[1])
            tri += H[4] * (dx[2] * gy[4] + dx[2] * gy[2] + dx[4] * gy[2])
            bracket = (
                axial_divided(y)
                - tri
                - pi / (a + (a * a + c * c).sqrt())
                - B(".022") * b * b
                - eta * dx[1] * gy[1] / 4
            )
            if bracket > 0 or axial(x) + d * d * bracket > 0:
                count += 1
                return
        assert depth < 43, (a, b, c, d, depth)
        if b - a >= d - c:
            mid = (a + b) / 2
            check_cell(a, mid, c, d, depth + 1)
            check_cell(mid, b, c, d, depth + 1)
        else:
            mid = (c + d) / 2
            check_cell(a, b, c, mid, depth + 1)
            check_cell(a, b, mid, d, depth + 1)

    check_cell(B(1) / 5, pi, B(0), pi)
    print(f"Z >= 1.8 u certified on {count} boxes and the small corner.")


if __name__ == "__main__":
    run()
