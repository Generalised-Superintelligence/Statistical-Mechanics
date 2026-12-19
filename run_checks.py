"""Run the numerical and finite checks accompanying the papers."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parent
AREA = ROOT / "fermi-gas" / "checks"
HEAT = ROOT / "lattice-entropy" / "support" / "thermal-crossover" / "checks"
LATTICE = ROOT / "lattice-entropy" / "checks"
GROUND = ROOT / "dipolar-ising" / "checks"
THERMAL = ROOT / "thermal-ising" / "checks"
FIELD = ROOT / "magnetic-response" / "checks"

# Each entry specifies a script, its complete arguments, and an optional smoke test.
CHECKS = {
    "disk": (AREA / "check_disk.py", "--radii 16 32 64 128 256 512 1024 1536", None),
    "annulus": (AREA / "check_annulus.py", "", None),
    "ellipse": (AREA / "check_area.py", "--entropy", None),
    "counts": (AREA / "check_counts.py", "", None),
    "squares": (AREA / "check_squares.py", "", None),
    "conditioned": (AREA / "check_conditioned.py", "", None),
    "matrix": (AREA / "check_matrix.py", "", "--sizes 8 16 32"),
    "slab": (AREA / "check_slab.py", "", None),
    "constants": (AREA / "check_constants.py", "", None),
    "thermal-disk": (HEAT / "crossover.py", "--region disk", None),
    "thermal-annulus": (
        HEAT / "crossover.py",
        "--region annulus",
        "--region annulus --sizes 16 32 --temps .36",
    ),
    "exterior": (HEAT / "exterior.py", "", "--sizes 32"),
    "calibration": (HEAT / "calibration.py", "", ""),
    "szego": (HEAT / "szego.py", "", ""),
    "lattice-origin": (LATTICE / "lattice.py", "--offset 0", "--offset 0 --sizes 6 10"),
    "lattice-shift": (LATTICE / "lattice.py", "--offset 1", "--offset 1 --sizes 6 10"),
    "row": (LATTICE / "row.py", "--order 96 --sizes 16 64 256 512", "--order 24 --sizes 8 16"),
    "bands": (LATTICE / "multiple_bands.py", "--jobs 1", None),
    "boundary-rows": (LATTICE / "boundary_rows.py", "--jobs 1", None),
    "rectangles": (LATTICE / "tilted_rectangles.py", "--jobs 1", None),
}

SMOKE = {
    "check_tangent",
    "check_hermite_constants",
    "check_mixed_triangle",
    "check_edge_shapes",
    "check_gap_diagram",
    "check_swaps",
}
# Register only the reviewed programs. Other scripts in these folders stay inactive.
DEFAULT_PROGRAMS = {
    GROUND: (
        "check_critical_windows.py",
        "check_diagonal.py",
        "check_dipolar.py",
        "check_ewald.py",
        "check_field_order.py",
        "check_first_stripe.py",
        "check_first_subdipolar.py",
        "check_heat_all.py",
        "check_hermite_coefficients.py",
        "check_hermite_constants.py",
        "check_hermite_triangle.py",
        "check_lower_powers.py",
        "check_lower_weights.py",
        "check_mixed.py",
        "check_mixed_alternative.py",
        "check_mixed_triangle.py",
        "check_plaquettes.py",
        "check_stripe_exponents.py",
        "check_tangent.py",
        "compare_nodes.py",
        "elementary.py",
        "independent_hermite.py",
        "phase_table.py",
        "verify_hermite_links.py",
    ),
    THERMAL: (
        "check_edge_runs.py",
        "check_edge_shapes.py",
        "check_first_checker.py",
        "check_gap_diagram.py",
        "check_next_checkers.py",
        "check_next_shapes.cpp",
        "check_s2_residual.py",
        "check_s2_shapes.cpp",
        "check_stripe_spectrum.py",
        "ordinary_shapes.py",
        "ordinary_shift.py",
    ),
    FIELD: ("check_swaps.py",),
}
for directory, filenames in DEFAULT_PROGRAMS.items():
    for filename in filenames:
        path = directory / filename
        if path.stem in CHECKS:
            raise RuntimeError(f"Duplicate check name: {path.stem}")
        CHECKS[path.stem] = (path, "", "" if path.stem in SMOKE else None)

CHECKS["lower-integer"] = (GROUND / "check_lower_powers.py", "--integer", None)
GROUPS = {
    "dipolar": (GROUND,),
    "thermal": (THERMAL,),
    "field": (FIELD,),
    "lattice": (LATTICE, HEAT),
    "gas": (AREA,),
}


def run(name, quick, out):
    script, full, short = CHECKS[name]
    options = short if quick else full
    env = dict(
        os.environ,
        OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
        OMP_NUM_THREADS="1",
        VECLIB_MAXIMUM_THREADS="1",
        BLIS_NUM_THREADS="1",
        PYTHONIOENCODING="utf-8",
        PYTHONPATH=os.pathsep.join(map(str, (AREA, GROUND))),
    )
    start = monotonic()
    command = [sys.executable, "-B", "-u", str(script), *options.split()]
    log = out / (name + ".txt")
    with log.open("w", encoding="utf-8") as stream, TemporaryDirectory() as tmp:

        def invoke(argv):
            return subprocess.run(
                argv, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT, check=False
            )

        if script.suffix == ".cpp":
            binary = Path(tmp) / name
            proc = invoke(
                [env.get("CXX", "c++"), "-std=c++17", "-O3", str(script), "-o", str(binary)]
            )
            if proc.returncode == 0:
                proc = invoke([str(binary)])
        else:
            proc = invoke(command)
    elapsed = monotonic() - start
    status = "PASS" if proc.returncode == 0 else "FAIL"
    print(f"{status}  {name}  {elapsed:.1f}s  {log.relative_to(ROOT)}", flush=True)
    if proc.returncode:
        print("\n".join(log.read_text(encoding="utf-8").splitlines()[-12:]), flush=True)
    return proc.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--quick", action="store_true", help="run the shorter selection")
    parser.add_argument(
        "--list", action="store_true", help="print selected programs without executing them"
    )
    select = parser.add_mutually_exclusive_group()
    select.add_argument("--only", nargs="+", choices=tuple(CHECKS))
    select.add_argument("--group", choices=tuple(GROUPS))
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Use Python with assertions enabled.")
    if args.jobs < 1:
        parser.error("--jobs must be positive.")
    names = list(dict.fromkeys(args.only or CHECKS))
    if args.group:
        names = [n for n in names if CHECKS[n][0].parent in GROUPS[args.group]]
    if args.quick:
        names = [name for name in names if CHECKS[name][2] is not None]
    if not names:
        parser.error("No selected checks have a quick version.")
    for name in names:
        if not CHECKS[name][0].is_file():
            parser.error(f"Missing program for {name}")
    if args.list:
        for name in names:
            script, full, short = CHECKS[name]
            print(name, script.relative_to(ROOT), *(short if args.quick else full).split())
        return
    out = ROOT / "replay" / ("quick" if args.quick else "full")
    out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(run, name, args.quick, out) for name in names]
        failures = sum(f.result() != 0 for f in as_completed(futures))
    print(f"{len(names)-failures} of {len(names)} checks completed successfully.")
    raise SystemExit(1 if failures else 0)


if __name__ == "__main__":
    main()
