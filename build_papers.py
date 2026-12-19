"""Rebuild research PDFs in replay/papers and compare their text to the tracked copies."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import gzip
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
MAIN = ("Dipolar", "Coexist", "Swaps", "Crystal", "Area")
PAPERS = {
    "Dipolar": ("dipolar-ising", "Ground-states"),
    "Coexist": ("thermal-ising", "Transition-curves"),
    "Swaps": ("magnetic-response", "No-magnetization-jumps"),
    "Crystal": ("lattice-entropy", "Lattice-area-law"),
    "Area": ("fermi-gas", "Fermi-gas-area-term"),
    "Summable": ("dipolar-ising/support/inverse-powers", "All-summable-powers"),
    "Thermal": ("thermal-ising/support/stripe-order", "Stripe-order"),
    "Heat": ("lattice-entropy/support/thermal-crossover", "Fermi-gas-crossover"),
}


def pdf_text(path):
    # Layout extraction can reverse a stacked fraction when font metrics
    # change. Compare the content stream in order, page by page.
    raw = subprocess.check_output(["pdftotext", "-raw", str(path), "-"])
    return [b"".join(page.split()) for page in raw.split(b"\f")]


def compile_tex(source, name, dest):
    dest.mkdir(parents=True, exist_ok=True)
    command = [
        "pdflatex",
        "-no-shell-escape",
        "-recorder",
        "-halt-on-error",
        "-interaction=nonstopmode",
        f"-output-directory={dest}",
        name + ".tex",
    ]
    with (dest / "build.txt").open("wb") as log:
        for _ in range(3):
            subprocess.run(
                command,
                check=True,
                cwd=source,
                stdout=log,
                stderr=subprocess.STDOUT,
                env=dict(os.environ, SOURCE_DATE_EPOCH="1797292800"),
            )
    report = (dest / (name + ".log")).read_text(errors="replace")
    warnings = [line for line in report.splitlines() if "Warning:" in line or "Overfull" in line]
    return dest / (name + ".pdf"), warnings


def bundle(source, name, title, dest, reference):
    """Package only the local TeX inputs, then rebuild from the unpacked files."""
    inputs = set()
    for row in (dest / (name + ".fls")).read_text().splitlines():
        if row.startswith("INPUT "):
            path = (source / row[6:]).resolve()
            if path.is_relative_to(source) and path.suffix == ".tex":
                inputs.add(path)
    if source / (name + ".tex") not in inputs:
        raise RuntimeError(f"Missing main source for {name}")
    out = ROOT / "replay" / "sources"
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as directory:
        tmp = Path(directory)
        archive = tmp / (title + ".tar.gz")
        with gzip.GzipFile(str(archive), "wb", mtime=0) as stream:
            with tarfile.open(fileobj=stream, mode="w") as tar:
                for path in sorted(inputs):
                    entry = tarfile.TarInfo(str(path.relative_to(source)))
                    entry.size = path.stat().st_size
                    with path.open("rb") as data:
                        tar.addfile(entry, data)
        isolated = tmp / "src"
        with tarfile.open(archive) as tar:
            tar.extractall(isolated, filter="data")
        rebuilt, warnings = compile_tex(isolated, name, tmp / "out")
        if warnings or pdf_text(rebuilt) != pdf_text(reference):
            raise RuntimeError(f"Failed isolated rebuild of {name}: {warnings}")
        archive.replace(out / archive.name)
        print(f"{title}: {len(inputs)} TeX files, isolated build passed", flush=True)


def build(job):
    folder, name, title, package = job
    base = ROOT / folder
    source = base / "source"
    dest = ROOT / "replay" / "papers" / name
    file, warnings = compile_tex(source, name, dest)
    reference = base / (title + ".pdf")
    same = pdf_text(file) == pdf_text(reference)
    print(name, "same text" if same else "text differs", *warnings, sep="  ", flush=True)
    if package and same and not warnings:
        bundle(source, name, title, dest, file)
    return same and not warnings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    select = parser.add_mutually_exclusive_group()
    select.add_argument("--only", nargs="+", choices=tuple(PAPERS))
    select.add_argument("--main", action="store_true", help="check the five main papers")
    select.add_argument(
        "--bundle-main",
        action="store_true",
        help="also package and test the five main source archives",
    )
    select.add_argument(
        "--bundle-all", action="store_true", help="package and test all eight source archives"
    )
    args = parser.parse_args()
    if args.main or args.bundle_main:
        args.only = MAIN
    if args.jobs < 1:
        parser.error("Provide a positive job count.")
    jobs = [
        (folder, name, pdf, args.bundle_main or args.bundle_all)
        for name, (folder, pdf) in PAPERS.items()
        if not args.only or name in args.only
    ]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        checks = list(pool.map(build, jobs))
    print(
        f"{sum(checks)} of {len(jobs)} papers have matching text with no layout or citation warning."
    )
    raise SystemExit(0 if all(checks) else 1)


if __name__ == "__main__":
    main()
