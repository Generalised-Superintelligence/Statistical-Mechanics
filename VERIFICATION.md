# Verification

The five results have 45 main Lean statements. The [verification script](verify_proofs.py) lists their names in `RESULTS`. A statement can express one part of a theorem, an equivalent formulation or a corollary.

| Paper | Selector | Statements | Scope |
| --- | --- | ---: | --- |
| [Ground states](dipolar-ising/lean/README.md) | `ground` | 3 | Theorems 1 and 2 and the conjecture on compatible tori. The general inverse-power paper has a wider scope. |
| [Coexistence](thermal-ising/lean/README.md) | `coexistence` | 10 | Theorems 1–7 and latent heat. The inverse-cube application treats each fixed crossing. For general powers above $5/2$, Theorem 1 requires the two-orbit and Peierls hypotheses. |
| [Magnetic response](magnetic-response/README.md) | `field` | 3 | The classical Ising model, including a temperature-uniform bound. The quantum extension in the paper is outside this selection. |
| [Lattice entropy](lattice-entropy/lean/README.md) | `lattice` | 27 | Theorems 1–3, Corollaries 6–10 and Theorem 11, including the two quantitative counterexamples. |
| [Continuum entropy](fermi-gas/lean/README.md) | `continuum` | 2 | Theorem 1 at zero temperature for one-sided $C^2$ boundaries. The extension to Lipschitz cuts is outside this selection. |

A proof check establishes the printed Lean statement under its hypotheses. To compare it with a paper, start with the linked guide and inspect the definitions used in the statement. Each guide identifies the relevant modules.

## Build and replay

Use Python 3.12 and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) pins Lean 4.36.0 and the [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run commands from the repository root.

```sh
lake exe cache get
python3 verify_proofs.py --audit-only
```

[Audit.lean](Audit.lean) checks all four libraries. It rejects project axioms and checks theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`. The script also checks that every project module was loaded and that every required theorem was found.

To replay one result, use its selector from the table.

```sh
python3 verify_proofs.py --result field
```

To replay the larger selection of intermediate and final theorems, run

```sh
python3 verify_proofs.py --by-library
```

Each run starts with the build and audit. The replay exports the selected theorems and their dependencies with `leanexport`. Nanoda, `leanchecker` and `leanchecker-paranoid` each check the same export. Use `--jobs 4` to process the four libraries concurrently if memory permits.

### Reference exports

The recorded audit loaded 2,190 library modules and found 12,513 required theorems. All three checkers accepted the following exports. Compare the SHA-256 values with the output of `--by-library` using the pinned versions. A single-result export has a different digest.

| Library | Required theorems | Export SHA-256 |
| --- | ---: | --- |
| [Dipolar](dipolar-ising/lean/Dipolar.lean) | 4,290 | `711853b0947ce6482078f925a240a98e843834025a3b2ed7a0d379cd86a6907a` |
| [Thermal](thermal-ising/lean/Thermal.lean) | 828 | `6aa3d898f03369be0eb16a62ce9e0b3bcab09752ca210617bb480d6688ab0e6c` |
| [Lattice](lattice-entropy/lean/Lattice.lean) | 4,565 | `526b832efa23ea9456e1716c0cc6d9495a4c1647f25a88768d4f034f2ef2e748` |
| [Continuum](fermi-gas/lean/Continuum.lean) | 2,830 | `2ecc0b0d5879ce58754d87854fc9fed28e25c82712c99d4a287b30d8158db4eb` |

## Numerical checks

The [programs](run_checks.py) include finite enumerations, interval bounds and floating-point comparisons. Some report numerical errors for inspection. A successful exit only records that the program completed and its assertions held.

Use Python with assertions enabled. The two shape enumerations need a C++17 compiler. Set `CXX` to select a compiler.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 run_checks.py --list
python3 run_checks.py --quick --jobs 4
```

Omit `--quick` for all registered checks. Select a group with `--group dipolar`, `thermal`, `field`, `lattice` or `gas`. The runner sets the import paths for routines shared by several papers. Each program writes its own log in `replay/quick/` or `replay/full/`.

## Rebuild the papers

Install pdfLaTeX with the required fonts and packages, including Latin Modern, AMS, TikZ, microtype and booktabs. Poppler supplies `pdftotext`.

```sh
python3 build_papers.py --main
python3 build_papers.py --bundle-all --jobs 4
```

The first command rebuilds the five main PDFs. The second also includes the three supporting papers and tests each source archive in an empty directory. The [builder](build_papers.py) checks for TeX warnings and overfull boxes, then compares the extracted text page by page, ignoring whitespace. It leaves the original PDFs untouched. Output goes to `replay/papers/` and `replay/sources/`.
