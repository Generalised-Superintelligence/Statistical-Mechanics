# The area term for lattice Fermi entropy

[Paper](Lattice-area-law.pdf) · [LaTeX](source/Crystal.tex) · [Lean proofs](lean/README.md) · [Checks](checks/)

Translating a region by a fraction of a lattice spacing can change which sites lie inside it. The paper characterizes when the resulting entropy has the same area term as its average over translations.

- [Theorems 1 and 2](lean/Lattice/CrystalMain.lean) express the sampling error through counts of lattice sites that leave the region under a displacement.
- [Corollary 10](lean/Lattice/EllipsoidProbe.lean) shows how to test agreement for all regular dispersions using one ellipsoidal Fermi sea inside the period cell in dimension $d\geq 2$.
- [Theorem 11](lean/Lattice/RowFailure.lean) gives a smooth connected planar region with two different area coefficients along two sequences of integer sizes. The same sequences work for every nonempty open Fermi sea with one-sided $C^2$ boundary and closure inside the cell.

## Supporting argument

Sections 2–4 and 6 of [The area term across the thermal crossover of a free Fermi gas](support/thermal-crossover/Fermi-gas-crossover.pdf) supply estimates for the temperature dependence. The [source](support/thermal-crossover/source/Heat.tex) and [numerical comparisons](support/thermal-crossover/checks/) accompany the paper. See also Appendix B of the [continuum paper](../fermi-gas/Fermi-gas-area-term.pdf).

## Reproduction

Run from the repository root after [setup](../VERIFICATION.md). The lattice group includes the crossover calculations.

```sh
python3 verify_proofs.py --result lattice
python3 run_checks.py --group lattice
```
