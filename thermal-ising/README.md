# Low-temperature coexistence and phase selection

[Paper](Transition-curves.pdf) · [LaTeX](source/Coexist.tex) · [Lean proofs](lean/README.md) · [Checks](checks/)

At a crossing, two periodic patterns have the same ground-state energy. Which survives a small increase in temperature? For each fixed crossing in the inverse-cube model, the paper constructs the coexisting pure Gibbs states, finds the leading displacement of the transition and identifies the lowest-energy finite changes.

The temperature range can depend on the crossing. For general exponents $p>5/2$, the theorem assumes two minimizing orbits and a Peierls bound on the energy of defects.

## Where the proof starts

1. [Ground states](../dipolar-ising/Ground-states.pdf) identifies the competing periodic patterns. The [inverse-power comparison](../dipolar-ising/support/inverse-powers/All-summable-powers.pdf) cited as reference S supplies estimates for the general interaction.
2. [Stripe order at positive temperature](support/stripe-order/Stripe-order.pdf) develops the construction of the Gibbs states and the argument for purity. Its [LaTeX source](support/stripe-order/source/Thermal.tex) is included.
3. [The transition theorem](../dipolar-ising/lean/Dipolar/Coexistence.lean) uses the ground-state estimates in the `Dipolar` library. The [proof guide](lean/README.md) maps the seven theorems to their Lean statements.

Section 12 of the stripe-order paper explains how the zero-field energy estimates give the local bounds needed at a crossing.

The transition here occurs as the **exchange** varies. The [magnetic response paper](../magnetic-response/README.md) varies the **applied field**.

## Reproduction

Run from the repository root after [setup](../VERIFICATION.md).

```sh
python3 verify_proofs.py --result coexistence
python3 run_checks.py --group thermal
```
