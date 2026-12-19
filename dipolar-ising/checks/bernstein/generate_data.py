#!/usr/bin/env python3
"""Render the three exact scaled monomial matrices from the specified trial."""

import argparse
import hashlib
import importlib.util
import sys
from fractions import Fraction as Q
from math import factorial, lcm
from pathlib import Path


def load_trial(path):
    spec = importlib.util.spec_from_file_location("asym_trial", path)
    trial = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(trial)
    return trial


def render_columns(name, poly, m, n, scale):
    columns = [[int(scale * poly.get((i, j), 0)) for i in range(m + 1)] for j in range(n + 1)]
    for i in range(m + 1):
        for j in range(n + 1):
            assert Q(columns[j][i], scale) == poly.get((i, j), 0)
    lines = ["  [" + ", ".join(map(str, row)) + "]" for row in columns]
    return f"def {name} : List (List Int) := [\n" + ",\n".join(lines) + "\n]\n"


def render(path):
    trial = load_trial(path)
    trial.pi = Q(22, 7)
    trial.delta = Q(1, 12)
    assert (trial.c, trial.cp) == (Q(5, 8), Q(3, 8))
    f, g, r = trial.all_polys(6, 24, 11, 11, 11)
    strip = Q(11, 42)
    assert strip == trial.pi / (2 * 6)
    raw_far = r.copy()
    r[0, 0] -= strip
    cases = [
        ("smallPowers", f, 44, 11, (Q(0), Q(9, 4), Q(0), Q(1)), Q(43, 10000)),
        ("mediumPowers", g, 25, 10, (Q(9, 4), Q(6), Q(0), Q(169, 16)), Q(436, 10000)),
        ("farPowers", r, 0, 10, (Q(0), Q(0), Q(0), Q(169, 16)), Q(129, 10000)),
    ]
    scale = lcm(*(v.denominator for _, p, *_ in cases for v in p.values()))
    total = 0
    content = [
        "-- Data rendered by generate_data.py from the specified Python trial.",
        "-- Source SHA-256 " + hashlib.sha256(path.read_bytes()).hexdigest(),
        f"def powerScale : Nat := {scale}",
    ]
    for name, poly, m, n, domain, margin in cases:
        assert max(i for i, _ in poly) == m and max(j for _, j in poly) == n
        val, i, j = trial.grid(poly, *domain)
        assert val > margin
        if name == "farPowers":
            assert val == trial.grid(raw_far, *domain)[0] - strip
        total += (m + 1) * (n + 1)
        print(f"{name} {m}×{n}, minimum {float(val):.12f} at {i},{j}", file=sys.stderr)
        content.append(render_columns(name, poly, m, n, scale).rstrip())
    assert total == 837

    # Independent denominator products for a kernel reimplementation.
    moment_scale = lcm(
        *((100000 if n <= 10 else 9) * 4**n * (2 * n + k) for n in range(1, 12) for k in range(45))
    )
    factor_scale = factorial(22) * 8**22
    transport_scale = moment_scale * factor_scale**2
    axial_denominators = (
        [
            100000 * 4**n * factorial(2 * n + 2 * k) // factorial(2 * n)
            for n in range(1, 25)
            for k in range(1, 7)
        ]
        + [100000 * (2 * n + 1) * (2 * n + 2) for n in range(25)]
        + [100000 * 10**11, 24 * 24**3, 42]
    )
    source_scale = lcm(transport_scale, *axial_denominators)

    def exact_int(value, denominator):
        rational = value * denominator
        assert rational.denominator == 1
        return rational.numerator

    def lean_list(name, data):
        return f"def {name} : List Int := [" + ", ".join(map(str, data)) + "]"

    def lean_matrix(name, data):
        values = ["  [" + ", ".join(map(str, row)) + "]" for row in data]
        return f"def {name} : List (List Int) := [\n" + ",\n".join(values) + "\n]"

    moments = [exact_int(trial.moment(k), moment_scale) for k in range(45)]
    weights = trial.aa(6, 24)
    axial = [exact_int(weights[j], source_scale) for j in range(6)]
    mixed = [
        [exact_int(trial.p(i, j), transport_scale) for j in range(1, 12)] for i in range(1, 12)
    ]
    far = [exact_int(trial.p(0, j, True), transport_scale) for j in range(1, 12)]
    heat = []
    for r in range(3):
        for j in range(1, 12):
            leg = [exact_int(x, factor_scale) for x in trial.polynomial(2 - r, j)]
            heat.append([sum(c * moments[k + t] for t, c in enumerate(leg)) for k in range(23)])
    content += [
        f"def sourceScale : Nat := {source_scale}",
        f"def momentScale : Nat := {moment_scale}",
        lean_list("storedMoments", moments),
        lean_list("storedAxial", axial),
        lean_matrix("storedMixed", mixed),
        lean_list("storedFar", far),
        "set_option maxRecDepth 20000 in\nset_option maxHeartbeats 3000000 in\n"
        + lean_matrix("storedHeat", heat),
    ]
    return "\n\n".join(content) + "\n"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to verify the coefficient table.")
    here = Path(__file__).resolve().parent
    default_trial = here / "trial.py"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", type=Path, nargs="?", default=default_trial)
    parser.add_argument("--check", type=Path, help="compare the generated block to a Lean file")
    args = parser.parse_args()
    data = render(args.trial.resolve())
    if args.check:
        text = args.check.read_text()
        block = text.split("-- BEGIN EXACT DATA\n", 1)[1].split("-- END EXACT DATA\n", 1)[0]
        assert block == data, "the stored Lean data block differs from the regenerated data"
        print("Generated data matches the Lean module exactly.")
    else:
        print(data, end="")
