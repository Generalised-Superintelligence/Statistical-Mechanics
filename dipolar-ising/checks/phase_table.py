"""Ball enclosures of both candidate branches for the square lattice.

python phase_table.py --power 5 --width 12
Exponents from 3 to 6. At p=3 there is no finite J_c.
The exact ground-state claims depend on the ranges in the manuscript.
"""

import argparse
from flint import arb as A, ctx

ctx.dps = 85
pi = A.pi()


def terms(p, odd, N=50, M=24):
    # odd: checkerboard kernel. even: stripe kernel with zero mode removed.
    a = p / 2
    nu = a - A(1) / 2
    constant = 4 * pi.sqrt() / a.gamma()
    step = 2 * pi
    leading = pi if odd else step
    k = [leading + j * step for j in range(M)]
    first = leading + M * step
    prefactor = 4 * pi / (2 ** (p - 1) * a.gamma() ** 2)

    def K(n):
        # The two signed frequencies have weight prefactor times
        # integral_k^infty (t^2-k^2)^(a-1) exp(-nt) dt.
        # For t>=pi, 3<=p<=6 the power is bounded by t^4.
        val = constant * sum((v / (2 * n)) ** nu * (n * v).bessel_k(nu) for v in k)
        x = first * n
        tail = prefactor * (-x).exp() * (x**4 + 4 * x**3 + 12 * x * x + 24 * x + 24) / (n**5)
        ratio = (1 + step / first) ** 4 * (-n * step).exp()
        assert ratio < 1
        return val + A(0, tail / (1 - ratio))

    kernel = [A(0)] + [K(n) for n in range(1, N + 1)]
    # First-moment tail covers every distance-weighted sum too.
    ratio = (-leading).exp()
    tail = kernel[N] * ratio * ((N + 1) / (1 - ratio) + ratio / (1 - ratio) ** 2)

    def D(h):
        return sum(min(n % (2 * h), (-n) % (2 * h)) * kernel[n] for n in range(1, N + 1)) + A(
            0, tail
        )

    return D, sum(n * kernel[n] for n in range(1, N + 1)) + A(0, tail)


def crossings(power, limit=12):
    p = A(str(power))
    if power == "3":
        p = A(3)
    if power == "6":
        p = A(6)
    assert p >= 3 and p <= 6 and 1 <= limit <= 48
    K, Jstar = terms(p, True)
    plus, alias = terms(p, False)
    zero = pi.sqrt() * ((p - 1) / 2).gamma() / (p / 2).gamma()

    def stripe(h):
        z = sum(min(j, 2 * h - j) * (p - 1).zeta(A(j) / (2 * h)) for j in range(1, 2 * h))
        return plus(h) + zero * z / (2 * h) ** (p - 1)

    Jc = None if p == 3 else alias + zero * (p - 2).zeta()

    def get(D):
        y = [None] + [D(h) for h in range(1, limit + 2)]
        return [(h + 1) * y[h] - h * y[h + 1] for h in range(1, limit + 1)]

    c, s = get(K), get(stripe)
    seq = [0] + c + [Jstar] + s + ([Jc] if Jc is not None else [])
    for h, (a, b) in enumerate(zip(seq, seq[1:])):
        assert a < b, (h, a, b)
    return c, Jstar, s, Jc


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--power", action="append", help="decimal exponent in [3,6], repeatable")
    cli.add_argument("--width", type=int, default=12)
    args = cli.parse_args()
    for power in args.power or ["3", "5", "6"]:
        c, Jstar, s, Jc = crossings(power, args.width)
        print(
            "p =",
            power,
            " J* =",
            Jstar.str(34),
            " Jc =",
            Jc.str(34) if Jc is not None else "infinity",
        )
        print(" h    c_h (checkerboards)                               s_h (ordinary stripes)")
        for h, (x, y) in enumerate(zip(c, s), 1):
            print("%2d   %-50s %s" % (h, x.str(30), y.str(30)))
        if power == "3":
            assert abs(Jstar - A("0.44031223599068220183")) < A("1e-20")
            assert abs(s[0] - A("1.2585385182612923583")) < A("1e-19")
            if args.width >= 7:
                for i, v in [
                    (4, "0.440312185813804307"),
                    (5, "0.440312233987713515"),
                    (6, "0.440312235909853649"),
                ]:
                    assert abs(c[i] - A(v)) < A("1e-18")
                assert abs(s[5] - A("4.02934899897216770015")) < A("1e-20")
                assert abs(c[5] - A("0.44031223398771351456")) < A("1e-20")
            print("This script compares trial energies. The global proof is in Dipolar.tex.")
