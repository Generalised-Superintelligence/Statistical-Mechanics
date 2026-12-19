# Statistical mechanics

Kishan Kumar and Yashraj Shukla · Generalised Superintelligence

The first three papers study how competing interactions determine magnetic order. The last two ask how the boundary of a region contributes to the entropy of a free Fermi gas.

| Paper | Main result | Materials |
| --- | --- | --- |
| [Dipolar Ising ground states](dipolar-ising/Ground-states.pdf) | Classifies the stationary laws of minimum energy at every exchange strength. | [Guide](dipolar-ising/README.md) · [Lean](dipolar-ising/lean/README.md) |
| [Low-temperature coexistence](thermal-ising/Transition-curves.pdf) | Determines how each fixed crossing of stripe widths shifts as the temperature rises from zero. | [Guide](thermal-ising/README.md) · [Lean](thermal-ising/lean/README.md) |
| [Magnetic response](magnetic-response/No-magnetization-jumps.pdf) | Rules out jumps in the classical magnetization at any applied field for repulsive tails with $d < s \leq d+1$. | [Guide](magnetic-response/README.md) · [Lean](thermal-ising/lean/Thermal/FieldPressure.lean) |
| [Lattice Fermi entropy](lattice-entropy/Lattice-area-law.pdf) | Characterizes when sampling at a fixed lattice shift gives the same area term as averaging over shifts. | [Guide](lattice-entropy/README.md) · [Lean](lattice-entropy/lean/README.md) |
| [Continuum Fermi entropy](fermi-gas/Fermi-gas-area-term.pdf) | Calculates the term after the leading logarithm at zero temperature and bounds the remainder. | [Guide](fermi-gas/README.md) · [Lean](fermi-gas/lean/README.md) |

Each guide links to the paper, its LaTeX source and the programs used to check the calculations. The coexistence and lattice entropy guides also identify the supporting papers used in the proofs.

## Verification

[Proof coverage and reproduction instructions](VERIFICATION.md) list the statements checked in Lean, their hypotheses and the limits of each claim. The five papers share four Lean libraries. The two stripe papers use the same ground-state estimates, and the field theorem belongs to the `Thermal` library.

With [Elan](https://github.com/leanprover/elan) and Python 3.12 installed, run the following commands from the repository root to build and audit the proofs.

```sh
lake exe cache get
python3 verify_proofs.py --audit-only
```

## Research methodology

The authors used Generalised Superintelligence’s Discovery Engine, a model-agnostic AI research system, to develop the mathematical arguments, conduct computational experiments, formalize proofs in Lean and prepare the manuscripts. The research was conducted from 14 to 18 December 2026. The authors take full responsibility for the results and all claims made in these papers.

## License

The original work in this repository, including the papers, Lean proofs and verification code, is licensed under the [Apache License, Version 2.0](LICENSE).
