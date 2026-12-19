"""Arb interval certificate for the first ordinary stripe crossing (d=2,p=3).

Run with Python 3 and python-flint:
    python check_first_stripe.py
The companion check_tangent.py evaluates the mixed Fourier constant.
No data files or floating-point approximations enter the assertions.
"""

from flint import arb, ctx

from check_tangent import direct_integral, one_half, poisson_integral

ctx.dps = 80

pi = arb.pi()
line_cutoff = 24
transverse_cutoff = 14


def ball(error):
    return arb(0, error)


def transverse_line(n, first_frequency):
    """Nonzero-frequency Poisson sum with first pole at this frequency."""
    step = 2 * pi
    total = arb(0)
    for j in range(transverse_cutoff):
        frequency = first_frequency + step * j
        total += 4 * frequency * (n * frequency).bessel_k(1) / n

    # The omitted term is 4*int_frequency^infinity
    # exp(-n*t)*sqrt(t**2-frequency**2) dt. Use sqrt(...) <= t,
    # then sum the resulting arithmetic-geometric series.
    frequency = first_frequency + step * transverse_cutoff
    ratio = (-n * step).exp()
    omitted = (
        4
        * (-n * frequency).exp()
        / n
        * ((frequency + arb(1) / n) / (1 - ratio) + step * ratio / (1 - ratio) ** 2)
    )
    return total + ball(omitted)


def make_line(first_frequency):
    return [
        arb(0),
        *(transverse_line(n, first_frequency) for n in range(1, line_cutoff + 2)),
    ]


def estimate(line, first_frequency, weight, bound):
    """Sum weight(n)*line(n), assuming |weight(n)| <= bound*n**6."""
    value = sum(weight(n) * line[n] for n in range(1, line_cutoff + 1))
    omitted_index = line_cutoff + 1
    ratio = (arb(omitted_index + 1) / omitted_index) ** 6 * (-first_frequency).exp()
    assert ratio < 1
    error = bound * omitted_index**6 * line[omitted_index] / (1 - ratio)
    return value + ball(error)


def main():
    minus = make_line(pi)
    plus_correction = make_line(2 * pi)
    half_turn_cos = (1, 0, -1, 0)
    half_turn_sin = (0, 1, 0, -1)

    zeta_three = arb(3).zeta()
    F = -3 * zeta_three / 4 + estimate(minus, pi, lambda n: 1, 1)
    Lprime0 = 2 * estimate(minus, pi, lambda n: n * n, 1)
    Lsecond_left = 4 * estimate(minus, pi, lambda n: (-1) ** n * (n**4 - n * n), 1) / 3
    D1 = estimate(minus, pi, lambda n: n % 2, 1)
    Jstar = estimate(minus, pi, lambda n: n, 1)

    rise = pi**2 / 8 + estimate(
        plus_correction, 2 * pi, lambda n: half_turn_cos[n % 4] - (-1) ** n, 2
    )
    Rprime_half = pi + 2 * estimate(plus_correction, 2 * pi, lambda n: n * half_turn_sin[n % 4], 1)
    Rthird0_div_6 = (
        arb(16) / 45
        + 4
        * estimate(
            plus_correction, 2 * pi, lambda n: (-1) ** (n + 1) * n**2 * (n**2 - 1) * (n**2 - 4), 1
        )
        / 45
    )

    gamma = (direct_integral(10)[0] + poisson_integral(3)[0]) / (8 * (3 * one_half).gamma())
    A = 16 * gamma - Lsecond_left
    m = 2 * rise
    c = 2 * (Rprime_half - m)
    r = m - c / 2
    geometry_coefficient = arb(2) / 3
    left_slope_cap = Lprime0
    residual = arb("0.038")
    unit_slack = arb("0.001")
    # On the left, the gap to the polynomial and product terms is
    # at least left_margin*(-q). On [-1,0],
    # q**2*(q-1/2)**2 <= 9*(-q)/4.
    left_margin = m - 3 * c / 2 + 3 * geometry_coefficient / 4 - left_slope_cap
    # On the right, the Hermite gap is at least
    # R'''(0)*q*(q-1/2)**2/6, and q >= q**2.
    assert Lprime0 < arb("0.908")
    assert c > arb("1.348")
    assert c - geometry_coefficient > 2 * arb(".34")
    assert A > arb("0.850")
    assert A - 5 * geometry_coefficient / 4 > unit_slack
    assert left_margin > arb("0.087")
    assert left_margin > 9 * residual / 4 + unit_slack
    assert Rthird0_div_6 > arb("0.35")
    assert residual < Rthird0_div_6
    assert Jstar < m / 2 < arb("1.259")

    eps = 2 * (Jstar - D1)
    plateau = 8 * gamma - 2 * eps
    assert plateau > arb("0.4177")
    assert residual > 16 * arb("0.0023")
    results = {
        "weak field radius": plateau,
        "F": F,
        "D1": D1,
        "J*": Jstar,
        "L'(0)": Lprime0,
        "L''(-1)": Lsecond_left,
        "R(1/2) - F": rise,
        "R'(1/2)": Rprime_half,
        "R'''(0) / 6": Rthird0_div_6,
        "gamma": gamma,
        "A = 16 gamma - L''(-1)": A,
        "m = 2 s_1": m,
        "s_1": m / 2,
        "c": c,
        "r": r,
        "left linear margin": left_margin,
        "certified squared residual": residual,
        "crossing field radius": residual / 16,
    }
    centres = {
        "J*": "0.440312235990682202",
        "D1": "0.427606094421103909",
        "gamma": "0.058575452236523820",
        "weak field radius": "0.417779051613877389",
        "L'(0)": "0.907251263847572961",
        "L''(-1)": "0.086648938344465122",
        "R'(1/2)": "3.191332243443038239",
        "R'''(0) / 6": "0.355556064476877899",
        "c": "1.348510413840907044",
        "A = 16 gamma - L''(-1)": "0.850558297439915997",
        "s_1": "1.258538518261292358",
    }
    for label, centre in centres.items():
        assert abs(results[label] - arb(centre)) < arb("1e-18"), label
    for label, value in results.items():
        print(f"{label:27} {value.str(35)}")
    print("All inequalities verified.")


if __name__ == "__main__":
    main()
