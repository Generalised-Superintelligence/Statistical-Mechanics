# The area term in the entropy of a free Fermi gas

[Paper](Fermi-gas-area-term.pdf) · [LaTeX](source/Area.tex) · [Lean proofs](lean/README.md) · [Checks](checks/)

For a spatial region enlarged by a factor $L$, the zero-temperature entropy has the expansion

$$
S_\alpha(L)= A_\alpha L^{d-1}\log L+B_\alpha L^{d-1}
+O(L^{d-1-\varepsilon}),\qquad \varepsilon>0.
$$

[Theorem 1](lean/Continuum/SmoothEntropy.lean) determines both coefficients for each fixed Rényi order $\alpha>0$ when the region and the Fermi sea are bounded and have one-sided $C^2$ boundaries. The [interval calculation](lean/Continuum/IntervalValue.lean) fixes the universal constant in the second coefficient.

The [lattice paper](../lattice-entropy/README.md) treats the additional error introduced by sampling a region on a grid. For the change with temperature, see the [thermal crossover paper](../lattice-entropy/support/thermal-crossover/Fermi-gas-crossover.pdf).

## Reproduction

Run from the repository root after [setup](../VERIFICATION.md).

```sh
python3 verify_proofs.py --result continuum
python3 run_checks.py --group gas
```
