"""Run the six checks listed in Appendix B of the inverse-power paper."""

import argparse
from pathlib import Path
import subprocess
import sys

CHECKS = (
    "check_stripe_exponents",
    "check_first_subdipolar",
    "check_lower_weights",
    "check_heat_all",
    "check_diagonal",
    "check_lower_powers",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summable", action="store_true", required=True)
    parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    command = [sys.executable, "-B", str(root / "run_checks.py"), "--only", *CHECKS]
    raise SystemExit(subprocess.call(command, cwd=root))


if __name__ == "__main__":
    main()
