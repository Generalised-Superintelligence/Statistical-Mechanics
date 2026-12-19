# Ground states of the square-lattice dipolar Ising model

[Paper](Ground-states.pdf) · [LaTeX](source/Dipolar.tex) · [Lean proofs](lean/README.md) · [Checks](checks/)

Which patterns minimize the energy when the nearest-neighbor exchange changes? Theorem 1 classifies the translation-invariant probability laws of minimum energy, including the mixtures allowed at ties. Theorem 2 gives bounds on the critical field.

The [finite-torus result](lean/Dipolar/FermiGiuliani.lean) treats the compatible sizes in [Fermi and Giuliani's Conjecture 1.1](https://arxiv.org/abs/2203.01249). The classification of stationary laws does not classify every individual infinite configuration stable against finite changes.

## Supporting argument

[Ground states of the square-lattice Ising model with competing interactions for every summable inverse power](support/inverse-powers/All-summable-powers.pdf) develops the comparison for general exponents. The [coexistence paper](../thermal-ising/README.md) uses this argument. The [source](support/inverse-powers/source/Summable.tex) and the six checks in Appendix B are included here.

## Reproduction

Run these commands from the repository root after [setup](../VERIFICATION.md).

```sh
python3 verify_proofs.py --result ground
python3 run_checks.py --group dipolar
```

For Appendix B alone, run `python3 -B dipolar-ising/verify.py --summable`. To compare the rational coefficient tables with the [Bernstein certificate](lean/Dipolar/AsymBernstein.lean), run

```sh
python3 -B dipolar-ising/checks/bernstein/generate_data.py --check dipolar-ising/lean/Dipolar/AsymBernstein.lean
```

The certificate records the SHA-256 digest of [the original coefficient generator](checks/bernstein/trial.py). Lean checks the integer inequalities directly.
