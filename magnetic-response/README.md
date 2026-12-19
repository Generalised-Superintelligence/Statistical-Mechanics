# No magnetization jumps at any field

[Paper](No-magnetization-jumps.pdf) · [LaTeX](source/Swaps.tex) · [Lean theorem](../thermal-ising/lean/Thermal/FieldPressure.lean) · [Swap check](checks/check_swaps.py)

For the classical Ising model on $\mathbb Z^d$, take any real nearest-neighbor exchange and a repulsive tail $g|x|^{-s}$ with $g>0$ and $d<s\leq d+1$. The limiting pressure is continuously differentiable in the applied field. The bound on the change in magnetization is uniform down to zero temperature.

This addresses [Problem 1 of Biskup, Chayes and Kivelson](https://arxiv.org/abs/math-ph/0608009). The paper also discusses quantum spins. The Lean statements below concern classical spins.

## Proof

| Statement | Conclusion |
| --- | --- |
| [`Thermal.Grid.problem_one`](../thermal-ising/lean/Thermal/Exterior.lean) | At positive temperature, arbitrary exterior spins give the same limiting free energy for a tail of unit strength. |
| [`Thermal.FieldPressure.all_fields`](../thermal-ising/lean/Thermal/FieldPressure.lean) | The field derivative is continuous at every real field for any positive tail strength. |
| [`Thermal.FieldPressure.classical`](../thermal-ising/lean/Thermal/FieldPressure.lean) | A single bound works for all temperatures and identifies the limiting spin densities, including at zero temperature. |

For $0<t\leq 1/2$, write $\alpha=s-d$. The bound on the increase in magnetization from $B$ to $B+t$ is a constant times $t^{(1-\alpha)/(1+\alpha)}$ for $\alpha<1$ and $1/\sqrt{\log(2/t)}$ for $\alpha=1$. The constant is independent of $B$ and temperature.

## Reproduction

The proof uses the shared [Thermal library](../thermal-ising/lean/Thermal/). Run from the repository root after [setup](../VERIFICATION.md).

```sh
python3 verify_proofs.py --result field
python3 run_checks.py --group field
```
