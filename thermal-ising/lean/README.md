# Coexistence and phase selection in Lean

[Paper](../Transition-curves.pdf) · [Guide](../README.md) · [Verification](../../VERIFICATION.md)

The transition proofs use the `Dipolar` modules listed below. The `Thermal` library also contains the [magnetic response theorem](../../magnetic-response/README.md).

Run `python3 verify_proofs.py --result coexistence` from the repository root.

## Main statements

| Paper | Lean statement | Statement |
| --- | --- | --- |
| Theorem 1, two orbits | [`Dipolar.OrbitInput.theorem_one`](../../dipolar-ising/lean/Dipolar/OrbitInput.lean) | Coexistence for inverse powers $p>5/2$ under the paper's two-orbit hypotheses and Peierls energy bound. |
| Theorem 1, inverse-cube application | [`Dipolar.Coexistence.transition`](../../dipolar-ising/lean/Dipolar/Coexistence.lean) | For every fixed $h\ge1$ and either ordinary or staggered stripes, the coexistence curve, all distinct pure Gibbs laws of both widths, periodic order, a pressure kink, and smoothness in temperature. |
| Theorem 2 | [`Dipolar.FirstExcitation.spectrum` and `Dipolar.FirstExcitation.selection`](../../dipolar-ising/lean/Dipolar/FirstExcitation.lean) | First staggered crossing, least-excitation gap, shift coefficient $1/2$, and convergence at fixed exchange to the equal mixture of the two Néel translates. |
| Theorem 3 | [`Dipolar.OrdinarySelection.theorem_three`](../../dipolar-ising/lean/Dipolar/OrdinarySelection.lean) | Full excitation list through $2.4$ at the first ordinary crossing, shift coefficient $1$, and selection of width one. |
| Theorem 4 | [`Dipolar.StaggeredSelection.theorem_four`](../../dipolar-ising/lean/Dipolar/StaggeredSelection.lean) | All later staggered crossings. Wall squares have density $1/w$, every other nonempty excitation costs strictly more than $0.046$ above the minimum, and the shift coefficient is $-h/2$. |
| Theorem 5 | [`Dipolar.SecondSelection.theorem_five`](../../dipolar-ising/lean/Dipolar/SecondSelection.lean) | Second ordinary crossing. Full excitation lists through $5.55$ and $4.55$ in widths two and three, shift coefficient $-2$, and selection of width three. |
| Theorem 6 | [`Dipolar.EveryCrossing.theorem_six`](../../dipolar-ising/lean/Dipolar/EveryCrossing.lean) | Every ordinary crossing $h\ge3$. Exact finite excitation lists through the narrower width's minimum, a strict gap comparison, shift coefficient $-h m_{h+1}$, and selection of the wider family. [`shift_and_selection`](../../dipolar-ising/lean/Dipolar/EveryCrossing.lean) applies for $h\ge2$. |
| Theorem 7 | [`Dipolar.ExcitationDiagram.theorem_seven`](../../dipolar-ising/lean/Dipolar/ExcitationDiagram.lean) | Least finite-change energy, all attaining shapes and a witness of attainment for every listed periodic minimizing pattern at every exchange. [`GroundStates.rows`](../../dipolar-ising/lean/Dipolar/GroundStates.lean) identifies the minimizing patterns. |

The [latent heat](../../dipolar-ising/lean/Dipolar/EveryHeat.lean) is nonzero at each fixed inverse-cube crossing. The leading shifts at inverse temperature $\beta$ have relative errors exponentially small in $\beta$. The number $m_w$ in Theorem 6 counts the minimizing edge-run lengths at width $w$. [`Dipolar.EveryHeat.all`](../../dipolar-ising/lean/Dipolar/EveryHeat.lean) proves the derivative expansion and signed nonzero latent heat at every fixed inverse-cube crossing, with a corresponding corner in the pressure at fixed exchange.

Theorem 1 for general $p>5/2$ begins with [`OrbitInput.Conditions`](../../dipolar-ising/lean/Dipolar/OrbitInput.lean). The two finite classes are spatial orbits, the patterns are periodic and antiperiodic, and the classes have different exchange signals. [`OrbitPair.Peierls`](../../dipolar-ising/lean/Dipolar/OrbitPair.lean) requires a positive cost per failed local window for any finite change of a reference pattern. These assumptions match Theorem 1 in the paper. The inverse-cube construction derives them for every fixed crossing from [`GibbsStability.crossing_cost`](../../dipolar-ising/lean/Dipolar/GibbsStability.lean) and [`SpinCutoff.exists_choice`](../../dipolar-ising/lean/Dipolar/SpinCutoff.lean).

## Gibbs phases and order

The physical conditional energy is defined in [Specification.lean](Thermal/Specification.lean), with internal bonds counted once and all interactions between the block and its actual exterior included. [GibbsLimit.lean](Thermal/GibbsLimit.lean) defines the DLR condition as invariance under conditional resampling on every finite block, tested against continuous observables. Its theorem `balanced_gibbs` derives the condition from the one-site spin-flip identities.

In [Phase.lean](Thermal/Phase.lean), `Ordered` requires an extremal Gibbs probability law, a bound on the mismatch probability at every site, summability of the absolute connected spin correlations, and symmetry of the means. Extremality in [Pure.lean](Thermal/Pure.lean) is among all Gibbs laws. [KernelMixing.lean](Thermal/KernelMixing.lean) derives this property from a common summable covariance kernel for local observables. The phase limit in `Phase.ordered_limit` preserves the entire mismatch profile.

The [inverse-cube curve statement](../../dipolar-ising/lean/Dipolar/Coexistence.lean) includes a distinct law for every periodic pattern in both competing families, with all these properties. If $\Delta b=2/[h(h+1)]$ is the difference of the two exchange signals, then for some $a>0$ the location error is at most

$$\frac{8T}{\Delta b}e^{-a/T},$$

and the exchange derivative of the dimensionless pressure has jump at least

$$\beta(\Delta b-16e^{-a\beta})>0.$$

The chosen laws converge weakly to the corresponding frozen patterns at zero temperature. The curve is continuously differentiable, has zero initial slope and is the unique exchange supporting the two ordered families at the stated accuracy. [PhasePath.lean](../../dipolar-ising/lean/Dipolar/PhasePath.lean) gives continuity and invariance under spatial symmetries of the reference.

## Constructing the coexistence curve

The following files give the route from the deterministic ground-state bound to the physical Gibbs laws.

- [OrbitPair.lean](../../dipolar-ising/lean/Dipolar/OrbitPair.lean) chooses a common period, windows that distinguish the patterns, and a cutoff making the remaining interaction small relative to the defect cost. [LocalizedEnergy.lean](../../dipolar-ising/lean/Dipolar/LocalizedEnergy.lean) gives the corresponding exact decomposition for the inverse cube.
- [GridAssembly](../../dipolar-ising/lean/Dipolar/GridAssembly.lean), [CellPeel](../../dipolar-ising/lean/Dipolar/CellPeel.lean) and [ShapeRecord](../../dipolar-ising/lean/Dipolar/ShapeRecord.lean) recover contours, separate holes and count possible records. [BinaryEnergy](../../dipolar-ising/lean/Dipolar/BinaryEnergy.lean) recovers the physical energy difference from the marked windows. [CellTest.tests](../../dipolar-ising/lean/Dipolar/CellTest.lean) supplies the finite comparison hypotheses.
- [SecantRoot](Thermal/SecantRoot.lean) tunes the next cutoff using the pressure difference. [FinalPressure.pressure](../../dipolar-ising/lean/Dipolar/FinalPressure.lean) gives the common limiting pressure with surface error. [ThermalArc.track](../../dipolar-ising/lean/Dipolar/ThermalArc.lean) constructs the temperature-dependent family of tuned roots.
- [SpatialDeletion](Thermal/SpatialDeletion.lean) and [Reveal](Thermal/Reveal.lean) control the covariance of local functions using the changes under successive deletions. [SpinDecay](../../dipolar-ising/lean/Dipolar/SpinDecay.lean), [ExpandingSquares](../../dipolar-ising/lean/Dipolar/ExpandingSquares.lean) and [StripeLimit](../../dipolar-ising/lean/Dipolar/StripeLimit.lean) pass these estimates and the physical spin-flip conditions to the infinite-volume laws.
- [Periodic](Thermal/Periodic.lean) compares the conditional and unrestricted pressures. [Kink](Thermal/Kink.lean) gives the one-sided derivative gap. [Clapeyron](Thermal/Clapeyron.lean), [OrbitCurve](../../dipolar-ising/lean/Dipolar/OrbitCurve.lean) and [Cooling](Thermal/Cooling.lean) obtain the differentiability of the coexistence curve. [HeatJump](Thermal/HeatJump.lean) relates distinct phase energy densities to the corner in the pressure as inverse temperature varies.

The reusable theorems in [Coexist](Thermal/Coexist.lean), [Cutoff](Thermal/Cutoff.lean), [Crossing](Thermal/Crossing.lean) and [SmoothPressure](Thermal/SmoothPressure.lean) express individual steps with explicit hypotheses. The main theorems in the table above include the physical hypotheses and the construction of the finite ensembles. [Concentration](Thermal/Concentration.lean) and [Pure](Thermal/Pure.lean) also contain independent abstract concentration and extremal-selection lemmas.

## Excitations and leading displacement

[CrossingCoefficient.coefficient](../../dipolar-ising/lean/Dipolar/CrossingCoefficient.lean) derives the first displacement from the density of the least excitations where the two families differ. [FirstLevel](Thermal/FirstLevel.lean) gives the pressure error. [Coexist.hard_exclusion_pressure](Thermal/Coexist.lean) proves a direct estimate for the finite gas, and [Cutoff.freeze_cutoff](Thermal/Cutoff.lean) transfers the finite-cutoff error to the limiting crossing.

For the staggered family, [BlockCount](../../dipolar-ising/lean/Dipolar/BlockCount.lean), [WallSpectrum](../../dipolar-ising/lean/Dipolar/WallSpectrum.lean) and [WallIsolation](../../dipolar-ising/lean/Dipolar/WallIsolation.lean) identify the square excitations, their energies and densities, and the gap to other configurations.

For ordinary stripes, [RunLength.minimum](../../dipolar-ising/lean/Dipolar/RunLength.lean) gives the exact set of minimizing run lengths, including ties. [RunAnchors.frequency](../../dipolar-ising/lean/Dipolar/RunAnchors.lean) gives the density $2/w$ for each prescribed edge-run length in a stripe of width $w\ge2$. [MixedEstimate.two_columns](../../dipolar-ising/lean/Dipolar/MixedEstimate.lean) and [MixedMany.bound](../../dipolar-ising/lean/Dipolar/MixedMany.lean) control changes occupying multiple columns. [EveryCrossing.test](../../dipolar-ising/lean/Dipolar/EveryCrossing.lean) covers every crossing $h\ge2$, including widths $3$ through $5$ by finite shape arguments and all larger widths by [BroadCrossing](../../dipolar-ising/lean/Dipolar/BroadCrossing.lean).

For Theorem 7, [NeelDiagram.minimum](../../dipolar-ising/lean/Dipolar/NeelDiagram.lean) gives the two changes of minimizing shape inside the Néel band. [StaggeredBands.minimum](../../dipolar-ising/lean/Dipolar/StaggeredBands.lean) gives the wall squares in all wider staggered bands. [AxialRight.minimum](../../dipolar-ising/lean/Dipolar/AxialRight.lean) treats the ordinary width-one band, including the accumulation exchange. [EveryCrossing.ordinary](../../dipolar-ising/lean/Dipolar/EveryCrossing.lean) gives the minimizing edge runs for every ordinary width of at least two. The final theorem also transports the equality cases to all translates and orientations.

## Order at fixed exchange

[FixedExchange.selected](../../dipolar-ising/lean/Dipolar/FixedExchange.lean) means that, on every fixed observation window and for every translation-invariant Gibbs law at the original exchange, the probability of failing to match the selected family decays exponentially as inverse temperature tends to infinity.

[ThermalSquares.all_sizes](../../dipolar-ising/lean/Dipolar/ThermalSquares.lean) gives a separate estimate at any inverse-cube exchange other than the accumulation point. A single allowed ground pattern fits a square of side $R$ except with probability at most $R^2 e^{1-\beta\kappa}$ for some $\kappa>0$. In a law at nearby exchange $K$, the bound increases by $4R^2\beta|K-J|$. These estimates support ordered behavior on growing squares. The pure periodic laws above are constructed along the tuned coexistence curves, and the complete phase diagram at arbitrary positive temperature remains open.
