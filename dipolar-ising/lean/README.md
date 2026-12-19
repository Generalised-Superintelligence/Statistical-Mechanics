# Dipolar Ising ground states in Lean

[Paper](../Ground-states.pdf) · [Guide](../README.md) · [Verification](../../VERIFICATION.md)

The proof starts with one-dimensional runs, compares their energy with the planar interaction, then identifies all laws that attain equality.

Run `python3 verify_proofs.py --result ground` from the repository root.

[Ground states of the square-lattice dipolar Ising model](../Ground-states.pdf) presents the energy bound and the classification of stationary minimizers in Theorem 1. Its main [LaTeX file](../source/Dipolar.tex) includes the sections linked below. The main results are [GroundStates.theorem_one](Dipolar/GroundStates.lean) and [CriticalField.theorem_two](Dipolar/CriticalField.lean). The [compatible-torus theorem](Dipolar/FermiGiuliani.lean) specializes the classification to the finite problem.

## The two physical line problems

The reduction in [Section 2](../source/dipline.tex) leaves two kernels. Each sums the inverse cube of the distance over one transverse lattice direction. The staggered sum alternates signs. The formal proof obtains positive mixtures for both by taking the Fourier transform of a single pulse.

| Argument | Lean result |
| --- | --- |
| Fourier transform | [HalfLaplace](Dipolar/HalfLaplace.lean) evaluates the complex Laplace integral of a square root. [Wave](Dipolar/Wave.lean) identifies the squared Fourier modulus of $\sqrt{x}\exp(-2\pi n x)$ on the positive half-line as a constant times $(n^2+y^2)^{-3/2}$. |
| Positive mixtures | [Periodization](Dipolar/Periodization.lean) proves the overlap identity by Poisson summation with a shift of zero or one half. [PhysicalMix](Dipolar/PhysicalMix.lean) extracts a positive measure with ratio strictly between zero and one. |
| Crossing limits | [KernelBounds](Dipolar/KernelBounds.lean) bounds the ordinary kernel below by $2/n^2$ and gives exponential decay for the staggered kernel. [Moments](Dipolar/Moments.lean) proves the mass identities. [LinePhase](Dipolar/LinePhase.lean) proves that the ordinary crossings diverge and the staggered crossings tend to the finite first moment. |
| Sharp comparison | [LineSeries](Dipolar/LineSeries.lean) and [PhysicalLine](Dipolar/PhysicalLine.lean) justify the sums and integrals. `SiteEnergy.line_lemma` in [SiteEnergy](Dipolar/SiteEnergy.lean) compares the energy with the site-weighted equal-run average. Equality is equivalent to support on constants and periodic equal runs. |
| Minimizers | [LineOptimum](Dipolar/LineOptimum.lean) separates the losses due to unequal lengths, nonoptimal widths and constant components. [UniformRun](Dipolar/UniformRun.lean) constructs an invariant minimizing orbit. `LinePhase.minimum` proves attainment and the sharp bound. [Orbit](Dipolar/Orbit.lean) and [LineLaw](Dipolar/LineLaw.lean) prove the two-sided classification and equal mass of all translates of each width. At the staggered threshold and above it, only constant lines minimize. |

All line energies use the constant line as their zero. A stationary sequence is represented by a measurable spin on a probability space with an invertible measure-preserving shift. The equality statement allows a mixture of two widths at a crossing. A single minimizing line keeps the same width along its entire length.

## From spins to runs

[SpinEnergy.lean](Dipolar/SpinEnergy.lean) starts with a measurable two-valued spin, a measure-preserving measurable embedding and a finite measure. For $0<q<1$ it sums the discounted probability that the spin agrees with its future value. The two possible answers at the next sign change are complementary.

- `wall_identity` turns the full spin-pair series into an integral over the wall event. The argument also covers measures with zero wall density.
- `spin_run_rigidity` identifies the equality case using the first return to a wall.
- `sharp_spin_bound` compares the actual discounted spin energy to its equal-run reference. Equality holds exactly when almost every wall has the same length for every subsequent run.

## The stationary line comparison

[LineRigidity.lean](Dipolar/LineRigidity.lean) formalizes the analytic run comparison in [Section 3](../source/dipline.tex). Here the space carries a finite measure and the shift from one wall to the next preserves it. Run lengths are measurable positive integers almost everywhere. For $0<\xi<1$ and $a(x)=\xi^{h(x)}$, the module proves the following.

| Theorem in `Dipolar.LineRigidity` | Checked statement |
| --- | --- |
| `run_identity` | The pointwise loss is a weighted square plus the increment of the potential $z-z^2/2$. |
| `bounded_recurrence_solution` | For measurable coefficients in $[0,q]$ with $q<1$, the alternating series gives a measurable solution in $[0,1]$ of $z=1-a\,z\circ\tau$. |
| `stationary_exponential_run_comparison` | The integral of $1/(1+a)-z$ is nonnegative. It vanishes exactly when almost every forward shift orbit has constant run length. The proof uses measure preservation to cancel the potential and a contraction to prove the converse. |
| `exponential_run_comparison_exists` | The preceding comparison applies with the solution constructed by the series. Null sets on which a length is zero can be replaced by lengths of one. |
| `exponential_mixture_comparison` | The same inequality and equality criterion hold for an integrable positive mixture over a nonzero measure. Admissibility of the exponential parameter and recurrence holds almost everywhere in the mixing measure. |
| `crossings_increase` and `width_band_minimizers` | Strict discrete concavity of the interaction sums orders the crossings. Within a band the selected width minimizes over every positive integer width. Equality at another width occurs exactly at an adjacent tie. |
| `width_beats_constant` and `unbounded_crossing_phase` | Strictly increasing interaction sums and unbounded crossings give a finite width that beats the constant line at every exchange above crossing zero. |

[WallShift.lean](Dipolar/WallShift.lean) constructs the induced shift on a measurable wall event. Its theorem `nextWall_measurePreserving` proves invariance of the restricted finite measure for a measure-preserving embedding of the original configuration space. Poincaré recurrence gives the partition by first return time up to null sets. The images of the return pieces are disjoint, and finite total mass shows that their union also covers the event up to null sets.

The theorems `measurable_returnTime` and `returnTime_pos_ae` supply the run length. The theorem `wall_exponential_comparison` applies the previous comparison directly to this duration and the induced shift, including the equality criterion. The measure can be the unnormalized restriction to the wall event.

[WallAverage.lean](Dipolar/WallAverage.lean) proves the counting formula that converts wall averages into site averages in Section 3. The first-return towers are disjoint. Each of the $h$ levels of an $h$-site run has the same measure as its starting-wall event. For an invertible shift the union of the towers agrees almost everywhere with the set of sites having a wall at or before them.

The theorem `wall_to_past_site_conditional_lintegral` gives the formula $\mathbb E[g(H)\mathbf 1_{H<\infty}]=\rho\,\mathbb E_w[h_0g(h_0)]$ for nonnegative functions and a nonzero wall probability. The theorem `wall_to_past_site_integral` gives the unnormalized formula for real functions integrable on both sides. The theorem `integral_returnTime_eq_pastWall_mass` is Kac's identity for the wall event.

## The accumulation threshold

[WidthKernel.lean](Dipolar/WidthKernel.lean) derives the crossing hypotheses directly for a positive exponential mixture. For $0<x<1$ and $w>0$ almost everywhere under a nonzero measure, assume measurability and $\int w(1-x)<\infty$. Put

$$
D_n=\int w\frac{1-x^n}{1+x^n}.
$$

`Data.shape` proves strict increase and strict discrete concavity. The estimate $(1-x^n)/(1+x^n)\le n(1-x)$ gives $D_n/n\to0$ by dominated convergence. If a finite width beats the constant line and the crossings never reach the exchange, the line energies would decrease from a negative value while tending to zero. This proves that a minimizing finite width exists without a separate asymptotic estimate on consecutive differences.

`Data.finite_phase_iff` shows that for $J\ge0$ a finite optimal width strictly beats the constant line exactly when $J<\int w$. The integral may be infinite. `Moments.data` verifies these hypotheses for both physical kernels.

## Spectral comparison on the plane

For a normalized positive definite correlation $C$ on the square lattice, [SpectralDensity](Dipolar/SpectralDensity.lean) constructs a probability density on the torus from the pairs in a finite window. Its moment at displacement $a$ equals $C(a)$ times the fraction of the window that overlaps its translate. [Torus](Dipolar/Torus.lean) uses the same orthogonality theorem as the lattice fermion calculation. [SpectralLaw](Dipolar/SpectralLaw.lean) passes to a weak limit on expanding squares.

The estimate in [Section 4](../source/dipweak.tex) has a shorter proof for small fields. [GaussianProduct](Dipolar/GaussianProduct.lean) and [GaussianTheta](Dipolar/GaussianTheta.lean) normalize the finite Laurent products at their central coefficient. [ThetaGap](Dipolar/ThetaGap.lean) obtains a lower bound from the first factor and a geometric estimate on the tail. [PlaneKernel](Dipolar/PlaneKernel.lean) justifies the exchange of the sum with the Laplace integral. [MixedSymbol](Dipolar/MixedSymbol.lean) keeps only times above one, obtaining

$$
\sum_{i,j} K(i,j)\big(\cos(i x)-(-1)^i\big)\big(\cos(j y)-(-1)^j\big)
\ge \tfrac{25}{256}(1+\cos x)(1+\cos y).
$$

Here $K(0,0)=0$ and $K(i,j)=(i^2+j^2)^{-3/2}$ elsewhere. [SpectralGap](Dipolar/SpectralGap.lean) transfers this estimate to the correlation. [StaggerBound](Dipolar/StaggerBound.lean) proves $J_\star-D_1^-<1/75$ by pairing the tail of the alternating transverse series and using the support of the mixture.

## The stationary checkerboard theorem

[StrongField.checkerboards](Dipolar/StrongField.lean) covers all real $J\le J_*$ and $|B|\le3/5$. It gives the minimum energy, proves periodic attainment and characterizes every stationary law with that energy. The estimate in [Section 4](../source/dipweak.tex) uses the following separation.

Write $C=\mathbb E P^2/4$ and $M=2|\mathbb E s_0|$ for the plaquette and magnetization terms. Then $0\le M\le C$. The mixed energy is at least

$$
\frac{25}{512}(C-M)+\frac{327}{1000}M.
$$

- [IntegerFilter](Dipolar/IntegerFilter.lean) uses the even values of the sum of translated signs. The spectral mean of any nonempty product of factors $1+\cos(k\cdot a)$ is at least $M$.
- [PositiveFilters](Dipolar/PositiveFilters.lean) and [HeatPolynomial](Dipolar/HeatPolynomial.lean) apply this inequality to every remaining monomial after reserving the first mixed term. [FilterAverage](Dipolar/FilterAverage.lean), [HeatAverage](Dipolar/HeatAverage.lean) and [IntegratedHeat](Dipolar/IntegratedHeat.lean) take the limit and integrate in time.
- [QuarterTurn](Dipolar/QuarterTurn.lean) groups the Fourier tail in blocks of four. [QuarterIntegral](Dipolar/QuarterIntegral.lean) proves a lower bound of $0.654$ for the mixed symbol at $(\pi/2,\pi/2)$. [ExactPowers](Dipolar/ExactPowers.lean) supplies signed rounding bounds checked by integer arithmetic.

After paying for the line gain and field, the energy excess is at least $C/3000$. The numerical endpoint $3/5$ is a guaranteed interval, with no assertion of sharpness for the critical field.

- [Stationary](Dipolar/Stationary.lean) works on the full product space of Boolean spin configurations. [AxialSum](Dipolar/AxialSum.lean) and [PlaneEnergy](Dipolar/PlaneEnergy.lean) decompose the physical energy exactly, including exchange and external field.
- [Corners](Dipolar/Corners.lean) relates the spectral penalty to the sum of the four spins in a square. [LineGain](Dipolar/LineGain.lean) controls the energy saved by changing a run length. [CheckerBound](Dipolar/CheckerBound.lean) retains four nonnegative contributions and derives the equality conditions.
- [CheckerGeometry](Dipolar/CheckerGeometry.lean) proves that a vanishing square sum everywhere forces alternation in one direction. [OrbitWidth](Dipolar/OrbitWidth.lean) reads the run length at the origin. [CheckerLaw](Dipolar/CheckerLaw.lean) proves necessity and sufficiency of the support condition.
- [Board](Dipolar/Board.lean) represents the translates of a checkerboard by a position in a run and a sign. [BoardOrbit](Dipolar/BoardOrbit.lean) identifies the permitted samples explicitly. Translation invariance gives equal weights to all translates. At a tie a sample has one width, while the law may mix the two widths and their rotations.

## Open boundaries and individual configurations

[StrongField.checkerboards](Dipolar/StrongField.lean) combines the improved estimate with [CheckerTheorem.atom](Dipolar/CheckerTheorem.lean). It allows a different spin array at each square size. For every permitted pattern the open-square energy per site converges to the minimum, even if the origin of the square moves.

[OpenHamiltonian](Dipolar/OpenHamiltonian.lean) starts with the finite pair sum and zero diagonal. [TiledSquare](Dipolar/TiledSquare.lean) repeats one square periodically and chooses an origin uniformly. [OpenPairs](Dipolar/OpenPairs.lean) counts the pairs introduced across the boundary. [BoundaryError](Dipolar/BoundaryError.lean) bounds the absolute change per site by
$$
\frac12\sum_a |K_J(a)|\left(1-\frac{|\Lambda\cap(\Lambda-a)|}{|\Lambda|}\right).
$$
Here $K_J$ includes the nearest-neighbor exchange. Summability makes the error vanish. [MeanSquare](Dipolar/MeanSquare.lean) proves the same estimate for expected open-square energies under a stationary law. [AtomicMinimum](Dipolar/AtomicMinimum.lean) then proves attainment for every configuration of positive probability in a minimizing law.

The theorem `near_minimum` controls the mean squared sum on a plaquette under the periodized law of any sequence whose densities approach the minimum. That quantity tends to zero.

## Ordinary stripes and the first crossing

[StripeTheorem.first_crossing](Dipolar/StripeTheorem.lean) continues the open-square bound, periodic attainment and classification through $J=s_1+0.34$. Below $s_1$ the only width is one. At $s_1$ both widths one and two are optimal. Just above $s_1$ only width two remains. [Plateau](Dipolar/Plateau.lean) gives the field bound from the line segment between $(J_*,0.6)$ and $(s_1,0.0023)$, then the constant $0.0023$. This proves the first part of Theorem 2.

The proof follows [Section 5](../source/dipfirst.tex) with the rational estimates in [Appendix B](../source/dipbounds.tex). The clipping coefficient is $13/20$ in this argument.

- [AngularProduct](Dipolar/AngularProduct.lean), [EdgeMinorant](Dipolar/EdgeMinorant.lean) and [FourierSquare](Dipolar/FourierSquare.lean) compare each frequency pair to the edge of the square at the same sum of cosines. The first Jacobi factor and a signed polynomial integral give a coefficient of $0.82$.
- [EdgeSeries](Dipolar/EdgeSeries.lean) sums each geometric cosine series. [ZeroMode](Dipolar/ZeroMode.lean) separates the ordinary moments $2/(n+1)^2$. [FirstKernel](Dipolar/FirstKernel.lean), [EdgeConstants](Dipolar/EdgeConstants.lean) and [EdgeMean](Dipolar/EdgeMean.lean) bound the other modes and the integrated coefficients. [EdgeInterpolation](Dipolar/EdgeInterpolation.lean) and [FirstSquare](Dipolar/FirstSquare.lean) prove the inequality at every real frequency.
- [LinearFilter](Dipolar/LinearFilter.lean) transfers covariances of finite linear filters to their Fourier multipliers. [Neighbours](Dipolar/Neighbours.lean) and [FilterMoments](Dipolar/FilterMoments.lean) apply this to the polynomial terms. [DiscreteSpins](Dipolar/DiscreteSpins.lean) and [Clipping](Dipolar/Clipping.lean) use the five possible signed averages and integrality of $8W$.
- [FirstIntegral](Dipolar/FirstIntegral.lean), [FirstBand](Dipolar/FirstBand.lean) and [FirstTransition](Dipolar/FirstTransition.lean) recover the physical Hamiltonian and prove the energy bound on both sides of $s_1$. At equality the mixed difference vanishes and the law has zero magnetization.
- [StripeGeometry](Dipolar/StripeGeometry.lean), [StripeLaw](Dipolar/StripeLaw.lean), [StripeEnergy](Dipolar/StripeEnergy.lean) and [StripeMinimum](Dipolar/StripeMinimum.lean) classify stationary laws supported on configurations varying in at most one direction, for every stripe width. Translations, rotations and mixtures are allowed. Beyond the first proven interval the missing step is to force that support and the sharp energy lower bound.

## Other checked parts of the paper

| Paper | Modules and representative theorems | Scope |
| --- | --- | --- |
| [Section 3](../source/dipline.tex) | [StaircaseChecks.lean](Dipolar/StaircaseChecks.lean), `wall_parity_count`, `wall_identity`, `geometric_second_difference_pos`, `crossing_difference`, `adjacent_energy_difference` | Finite wall count, pointwise algebra, strict discrete convexity of the geometric summand and consecutive crossing comparisons. |
| [Section 4](../source/dipweak.tex) and [Section 9](../source/dipmain.tex) | [StaircaseChecks.lean](Dipolar/StaircaseChecks.lean), `active_count_with_inactive`, `energy_defect_lower_bound`, `zero_mixed_difference_rigidity` | Finite activity accounting and combination of supplied lower bounds. The rigidity theorem proves that a Boolean spin array on $\mathbb Z^2$ with vanishing mixed difference depends on at most one coordinate. |
| [Section 5](../source/dipfirst.tex) and [Appendix D](../source/dipcost.tex) | [PlaquetteChecks.lean](Dipolar/PlaquetteChecks.lean), `clipping_cost`, `clipped_sign`, `odd_square_cost`, `decode` | Finite spin inequalities and reconstruction from boundary spins and square products. |
| [Sections 6–9](../source/diptri.tex) and [Sections 18–19](../source/dipgrid.tex) | [HermiteTriangleChecks.lean](Dipolar/HermiteTriangleChecks.lean), `planar_triangle`, `axial_triangle`, `low_frequency_match`, `high_frequency_match`, `hermite_remainder_nonnegative`, `cell_branch`, `exact_grid_scales` | Local spin inequalities, algebra of the axial projection and remainder, and selected cell and arithmetic deductions from stated inputs. |
| [Sections 13–17](../source/dipbalance.tex) | [AsymBernstein.lean](Dipolar/AsymBernstein.lean), `source_small_powers_exact`, `small_coefficients_positive`, `medium_coefficients_positive`, `far_coefficients_positive`. [AsymScalars.lean](Dipolar/AsymScalars.lean), `all_ten_density_enclosures`, `finite_width_charges`. [TransportChecks.lean](Dipolar/TransportChecks.lean), `repair_marginals`, `finite_split_geometry` | Exact arithmetic for specified rational data, Bernstein transformations and finite transport estimates. |

## Arbitrary ordinary stripe widths

For $h\ge 1$ the Lean proof covers the following steps of [Sections 6–9](../source/diptri.tex).

1. [SineBlock](Dipolar/SineBlock.lean) pairs a geometric sequence with a solution of the cosine recurrence. Its boundary terms give the zeroth and first moments and the symbol. [HermiteEdge](Dipolar/HermiteEdge.lean) proves the interpolation formula for one geometric ratio. [StripeContact](Dipolar/StripeContact.lean) integrates it against the inverse-cube interaction. The remainder vanishes at the frequencies of both widths.
2. [Triangle](Dipolar/Triangle.lean) and [TriangleLift](Dipolar/TriangleLift.lean) transfer the three-spin inequalities to any stationary spectral measure. The only condition on the coefficients after choosing legal lengths is nonnegativity of the tails $v_j$. [TriangleSymbol](Dipolar/TriangleSymbol.lean) gives the exact two-dimensional residual $Z$.
3. [EvenSignal](Dipolar/EvenSignal.lean) proves a magnetization estimate for arbitrary sums of translates of a binomial filter. [Diagonal](Dipolar/Diagonal.lean) specializes it to the four factors in [Section 10](../source/dipfield.tex).
4. [BandCost](Dipolar/BandCost.lean) proves the interpolation, equality case and classification for any interval whose endpoints pass the tests. [StripeBands](Dipolar/StripeBands.lean) gives the resulting lower bound for arbitrary samples, periodic attainment and the characterization of stationary minimizing laws.

## The second ordinary transition

[SecondTransition](Dipolar/SecondTransition.lean) proves the classification for $s_1\le J\le s_2$, including the exact ties at the two ends. Inside the interval every stationary minimizer is supported on the two orientations of width two and their translates. The field bound is the line joining $0.0023$ at the first crossing to $0.00016$ at the second, with strict inequality. The preceding bound through $s_1+0.34$ remains available.

The direct proof in [Appendix B](../source/dipbounds.tex) uses no quadrature mesh. [QuarterEdge](Dipolar/QuarterEdge.lean) strengthens the angular comparison in the region where both cosines are nonnegative. [SecondEnclosures](Dipolar/SecondEnclosures.lean) certifies the eight polynomial bounds. [SecondData](Dipolar/SecondData.lean) turns them into numerical enclosures for the physical coefficients and the remainder. [SecondSquare](Dipolar/SecondSquare.lean) combines the three regions of the square and proves both tests, including the field multiplier.

## Axial weights at every crossing

[AllTails.dominates](Dipolar/AllTails.lean) proves the nonnegativity of every axial weight in [Section 13](../source/dipbalance.tex). The proof works directly with the inverse-cube mixture.

- [WeightTails](Dipolar/WeightTails.lean) reduces a tail to six sums with a common summand. [TailCertificate](Dipolar/TailCertificate.lean) checks three polynomial inequalities. By [OddTail](Dipolar/OddTail.lean) the cubic inequality alone controls every higher term of the hyperbolic sine series and the nonzero transverse frequencies.
- [LogMoment](Dipolar/LogMoment.lean) evaluates the central gamma integral. [Midpoint](Dipolar/Midpoint.lean) and [ShiftedGamma](Dipolar/ShiftedGamma.lean) bound the first four moments uniformly in the width. [FourthTail](Dipolar/FourthTail.lean) treats the exceptional last weight of width four with a direct polynomial minorant.

## Crossings three through nine

[FiniteBands.ninth](Dipolar/FiniteBands.lean) extends the lower bound on arbitrary samples, attainment by periodic stripes and the full stationary classification through the ninth ordinary crossing. At each crossing the endpoints and their mixtures are covered by `FiniteBands.ties`. At $s_9$ this is the tie of widths nine and ten. The uniform field bound on the ordinary branch through that crossing is $|B|<9/685900$.

The verification uses integer arithmetic throughout.

1. [Radix](Dipolar/Radix.lean), [Monomials](Dipolar/Monomials.lean) and [Packed](Dipolar/Packed.lean) give a coefficient sign test by evaluating at two powers of two. A degree bound keeps monomials at distinct positions. Every coefficient fits below its guard bit. [PackedRange](Dipolar/PackedRange.lean) cancels common terms before taking interval bounds.
2. [Reciprocal](Dipolar/Reciprocal.lean) checks one polynomial per width. [RationalMoments](Dipolar/RationalMoments.lean) integrates the resulting powers exactly. [EdgeIntervals](Dipolar/EdgeIntervals.lean) includes all transverse frequencies and certifies the 84 intervals in [FiniteWeights](Dipolar/FiniteWeights.lean).
3. [CornerRows](Dipolar/CornerRows.lean) and [CornerCode](Dipolar/CornerCode.lean) put the cosine recurrences over a common denominator. [CornerChart](Dipolar/CornerChart.lean) proves that each check covers a closed region. [FourierCover](Dipolar/FourierCover.lean) combines the regions and [FiniteCorners](Dipolar/FiniteCorners.lean) checks each crossing in [Appendix B](../source/dipbounds.tex).

## Zero field through crossing 31

[LateBands.through](Dipolar/LateBands.lean) treats every exchange from the accumulation point through $s_{31}$. At the upper endpoint the stationary minimizers are precisely the invariant laws supported on stripes of widths 31 and 32.

The argument reduces to a shrinking frequency window. Put $a=\pi/(h+1)$. The axial remainder vanishes at $a$ and $3a$. [MixedOrder](Dipolar/MixedOrder.lean) proves that the mixed part increases with either cosine drop. We may therefore replace the larger angle by $3a$ when the smaller one lies in $[0,a]$, and replace both by $a$ when both exceed $a$. The replacement at $3a$ is needed only for angles above $3a$. The cost of the original triangle is still charged. [TriangleCap](Dipolar/TriangleCap.lean) bounds it by eight times the long-jump mass.

[NodeWindow](Dipolar/NodeWindow.lean) gives the precise tests on $[0,3a]\times[0,a]$, on the right edge and at the single point $(a,a)$. [WiderWeights](Dipolar/WiderWeights.lean) and [LateWeights](Dipolar/LateWeights.lean) supply 902 coefficient intervals for widths ten through 31. [NodeChart](Dipolar/NodeChart.lean) verifies the inequalities on entire rectangles, including their axes. The certificates are in [WiderChecks](Dipolar/WiderChecks.lean), [LateLower](Dipolar/LateLower.lean) and [LateUpper](Dipolar/LateUpper.lean).

## Every larger width

[WideEnclosure](Dipolar/WideEnclosure.lean) bounds the central part of every coefficient for $h\ge20$. Write $m=h+1/2$, $s=j/m$ and $1\le j\le h$. [WideControl](Dipolar/WideControl.lean) proves
$$
s^2\left|m^2 \widetilde H_j-(2/s^2-F(s))\right|\le 1/625,\qquad
\left|m^2 H_{2h+1-j}-B(s)\right|\le 41s/100000 .
$$
Here $\widetilde H_j$ retains only the central transverse mode at $j=1,2$ and equals $H_j$ otherwise. [WideProfile](Dipolar/WideProfile.lean) gives the two polynomials. The first omission has zero cost in the rectangle test. The second has nonnegative cost.

[MeshError.comparison](Dipolar/MeshError.lean) compares any two midpoint sums by refining them to a common odd grid. It needs a bound on the second derivative and a linear bound near zero. [Frequency](Dipolar/Frequency.lean) gives the derivative estimates for the mixed cosine difference. [FrequencyScale](Dipolar/FrequencyScale.lean) controls the change in the radial variable.

[ProfileMesh.uniform](Dipolar/ProfileMesh.lean) compares every width from 32 onward with a single 96-site reference mesh. The integer split of each jump adds an offset with period four. [OffsetSum](Dipolar/OffsetSum.lean) bounds its centered part by summation by parts. [OffsetMix](Dipolar/OffsetMix.lean) accounts for the mean using two fixed offsets, $0$ and $1/256$.

[ReferenceReduction](Dipolar/ReferenceReduction.lean) leaves three rectangles in the squared frequencies $X,Y$. [MixedTaylor](Dipolar/MixedTaylor.lean) forms the difference of the cosine series before taking absolute values. This preserves the factor $XY$ as either frequency tends to zero.

| Rectangle | Required lower bound for the reference mean |
| --- | --- |
| $[0,89]\times[0,10]$ | $447XY/100000$ |
| $[84,89]\times[0,10]$ | $3XY/3125$ |
| $[9,10]^2$ | $XY/500$ |

[ReferenceSigns](Dipolar/ReferenceSigns.lean) checks five integer inequalities in Lean. The two offsets give the same test on the third rectangle. [ReferencePolynomial](Dipolar/ReferencePolynomial.lean) interprets the coefficients. [ClosedReference](Dipolar/ClosedReference.lean) adds the endpoints by continuity.

[ZeroField.ground_states](Dipolar/ZeroField.lean) gives the sharp bound for arbitrary square samples, periodic attainment and the complete classification of stationary minimizing laws at every exchange. For $J\ge J_*$, `ZeroField.selected` accepts any optimal width. A tie preserves both widths in the equality statement.

## External field

[FieldAssembly](Dipolar/FieldAssembly.lean) bounds a product of two diagonal filters by the angular remainder. [FieldClassification](Dipolar/FieldClassification.lean) uses this estimate to keep the minimizing laws unchanged when $|B|<h/[800(h+1/2)^3]$ for $s_{h-1}\le J\le s_h$ and $h\ge2$. Equality in the field bound still preserves the energy infimum.

[TrialEnergy](Dipolar/TrialEnergy.lean) uses a stripe with unequal run lengths to bound the critical field from above. [FieldTail](Dipolar/FieldTail.lean) evaluates this upper bound to exponential accuracy. [CriticalField](Dipolar/CriticalField.lean) combines both estimates with the stronger low-width bounds in Theorem 2.

## Stationary laws and finite tori

[PatternTable](Dipolar/PatternTable.lean) identifies the real-space arrays at each exchange. [OrbitMixtures](Dipolar/OrbitMixtures.lean) gives the uniform weights within each orbit. [GroundStates](Dipolar/GroundStates.lean) packages the complete zero-field statement.

[TorusHamiltonian](Dipolar/TorusHamiltonian.lean) uses the subtracted interaction and periodic images of [Fermi and Giuliani](https://arxiv.org/html/2203.01249). [CompatibleSquare](Dipolar/CompatibleSquare.lean) classifies the minimizers whenever at least one optimal period divides the side. [FermiGiuliani.conjecture_1_1](Dipolar/FermiGiuliani.lean) gives the threshold $J\ge2$, the exact counts, and the limit of the minimum density even when neither period divides the side.

## Local stability

A bad window disagrees with every optimal pattern. The two relevant ensembles are stationary laws and finite changes to a single periodic background.

- [PeriodizeChange](Dipolar/PeriodizeChange.lean) puts the change into large cells and passes to the absolutely convergent displacement sums. [DensityConverse](Dipolar/DensityConverse.lean) proves the converse by cutting a patch from a stationary law. The constant in the inequality is the same in both directions.
- At a shared endpoint, a long straight wall can separate two admissible local spacings. [WallSwitch](Dipolar/WallSwitch.lean) and [SwitchKernel](Dipolar/SwitchKernel.lean) charge a switch using two consecutive runs. [Peierls](Dipolar/Peierls.lean) proves the finite-change bound. [Accumulation](Dipolar/Accumulation.lean) and [LocalStability](Dipolar/LocalStability.lean) identify the unique exceptional exchange for that bound and for the area-scaled stationary estimate in [Appendix G](../source/diprigid.tex).
- For a window of side $n+1$, [SharpWindow](Dipolar/SharpWindow.lean) proves that the greatest linear cost is $2(J-J_*)/n$ for $0<J-J_*\le1/(68n)$. Its stationary statement also includes $J=J_*$. [ExactWindows](Dipolar/ExactWindows.lean) gives the full piecewise-linear maximum for every energy budget when $0\le J-J_*\le1/(800n)$. Mixtures of neighboring staggered widths attain the segments. The logarithmic asymptotic in [Appendix F](../source/dipcritical.tex) is separate from this formal statement.
