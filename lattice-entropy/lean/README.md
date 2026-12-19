# Lattice Fermi entropy in Lean

[Paper](../Lattice-area-law.pdf) · [Guide](../README.md) · [Verification](../../VERIFICATION.md)

The table follows the order of the paper. [CrystalMain.sampling](Lattice/CrystalMain.lean) combines the first two theorems in terms of the operator traces.

Run `python3 verify_proofs.py --result lattice` from the repository root.

## Main statements

| Paper | Lean entry point | Conclusion |
| --- | --- | --- |
| Theorem 1 | [EdgeLaw.theorem_one](Lattice/EdgeLaw.lean) | Estimates at positive temperature and along cooling sequences, including zero. |
| Theorem 2 | [CrystalLaw.theorem_two](Lattice/CrystalLaw.lean) | The exit criterion, the cost of excess exits and the geometric conditions that make the cost vanish. |
| Theorems 1 and 2 | [CrystalMain.sampling](Lattice/CrystalMain.lean) | Both results in the notation of the operator traces, with a common boundary distribution. |
| Theorem 3 | [Failure.theorem_three](Lattice/Failure.lean) | A smooth connected window at a fixed shift with two distinct subsequential limits. |
| Quantitative corollary | [FailureGap.robust](Lattice/FailureGap.lean) | For the same cut and any real $a,b$, $\lvert S_f(L)/L-a\log L-b\rvert$ exceeds $3/25000$ at arbitrarily large integer sizes. |
| Corollary 6 | [RationalSampling.criterion](Lattice/RationalSampling.lean) | It suffices to test Fourier modes perpendicular to integer normals of positive surface area. |
| Corollary 6 | [RationalSampling.no_rational_normals](Lattice/RationalSampling.lean) | When every integer normal occurs on an area-zero set, the correction vanishes at every shift. |
| Corollary 7 | [FiniteSampling.finite](Lattice/FiniteSampling.lean) | With finitely many relevant axes one may test finitely many modes in the Fourier support. |
| Corollary 7 | [FiniteSampling.bounded](Lattice/FiniteSampling.lean) | Allowing integer combinations gives a bound of $d-1$ tests per axis. |
| Corollary 8 | [ProbeLaw.universal_iff](Lattice/ProbeLaw.lean) | The normalized variance discrepancy for a fixed cube tends to zero exactly when all regular dispersions agree with the geometric prediction. |
| Corollary 8 | [ProbeLaw.witness](Lattice/ProbeLaw.lean) | If the variance test fails, one cosine dispersion witnesses failure for every order and cooling schedule. |
| Corollary 8 | [ProbeLaw.counts](Lattice/ProbeLaw.lean) | For finitely many axes, one list of translations chosen from the cut alone tests agreement across all regular dispersions. |
| Corollary 9 | [EntropyProbe.generic](Lattice/EntropyProbe.lean) | Outside a countable set of dilations fixed by the reference sea, one entropy order tests all regular dispersions. |
| Corollary 9 | [EntropyProbe.infinite_iff](Lattice/EntropyProbe.lean) | Agreement for infinitely many admissible dilations, even with a different order at each dilation, is equivalent to universal agreement. |
| Equation (34) | [EllipsoidModes.line](Lattice/EllipsoidModes.lean) | On each line, the indices of the nonzero ellipsoid coefficients generate the whole group of integers. |
| Corollary 10 | [EllipsoidProbe.entropy](Lattice/EllipsoidProbe.lean) | Any fixed ellipsoid strictly inside a period cell works at any one positive Rényi order in $d\ge2$. |
| Corollary 10 | [EllipsoidProbe.number](Lattice/EllipsoidProbe.lean) | Number variance gives the same test. |
| Corollary 10 | [EllipsoidProbe.cooling](Lattice/EllipsoidProbe.lean) | A regular dispersion with this sea works for either observable and any one cooling schedule. |
| Corollary 10 | [EllipsoidProbe.disk](Lattice/EllipsoidProbe.lean) | The particular disk in Theorem 3 tests agreement for all regular planar dispersions. |
| Theorem 11 | [RowTurns.scales](Lattice/RowTurns.lean) | One smooth connected domain realizes accurate counts and frequent reversals on separate sequences at zero shift. |
| Theorem 11 | [RowRate.both](Lattice/RowRate.lean) | At every nonzero horizontal spacing the limiting exit excess on the second sequence is at least one fifth. |
| Equation (35) | [RowMarginal.parseval_line](Lattice/RowMarginal.lean) | The horizontal Fourier power off the origin equals the variance of the occupied section fraction. |
| Theorem 11 | [RowStrip.interior](Lattice/RowStrip.lean) | A nonempty open sea strictly inside the cell has positive section variance. |
| Theorem 11 | [RowSamples.cooling](Lattice/RowSamples.lean) | For a smooth dispersion with regular level, both observables have the same limiting excess for every cooling schedule. |
| Theorem 11 | [RowFailure.common](Lattice/RowFailure.lean) | One cut and one pair of sequences work simultaneously for all interior seas, including all positive orders. |
| Theorem 11 | [RowDisk.formula](Lattice/RowDisk.lean) | The unit disk gives $(32-3\pi)/(240\pi^3)$ for the lower bound in (35). |
| Theorem 11 | [RowDisk.robust](Lattice/RowDisk.lean) | For the unit disk every logarithmic fit has normalized error above $3/2000$ at arbitrarily large integers. |

[CrystalTrace](Lattice/CrystalTrace.lean) defines the local trace with its bulk term removed and the symmetric trace on the full lattice. [CrystalDefect](Lattice/CrystalDefect.lean) transfers the sampling criterion to these traces. [CrystalWindow](Lattice/CrystalWindow.lean) collects the bounds for smooth and polyhedral windows.

For a sequence of shifted samples, [LayerExit.joint](Lattice/LayerExit.lean) extracts a single subsequence and measure before the choice of dispersion, cooling rate or Rényi order. [LayerEmpirical](Lattice/LayerEmpirical.lean) constructs the measure from sampled sites, [LayerStationary](Lattice/LayerStationary.lean) proves invariance along the tangent layer and [LayerPair](Lattice/LayerPair.lean) counts occupied–vacant pairs. In [CrystalIncrement](Lattice/CrystalIncrement.lean) the integrated insertion cost gives the full correction. The weighted excess count gives the variance correction exactly and bounds the entropy correction from below.

To check the combined operator result and its two supporting statements, use `python3 verify_proofs.py --only Lattice.CrystalMain`.

The quantitative bound uses the first horizontal Fourier coefficient of the disk. Averaging the inequality $\cos x\ge 1-x^2/2$ over its two axes gives a real part at least $7/(32\pi)$. The gap in Theorem 3 is at least one twentieth of its squared modulus, hence greater than $3/12500$. A different slope makes the error unbounded along the first subsequence. At the correct slope, a single constant cannot approximate both limits within half the gap.

## Tests in Section 9

[LayerPeriods](Lattice/LayerPeriods.lean) identifies vanishing excess with invariance of the occupation pattern under translation along the tangent lattice. [LayerGenerators](Lattice/LayerGenerators.lean) extends this invariance to integer spans. [LayerBasis](Lattice/LayerBasis.lean) chooses the basis on each tangent lattice so that the tests impose no extra conditions on the others.

[BoxProbe](Lattice/BoxProbe.lean) proves that the reference cube has no zero Fourier coefficients. [CosineProbe](Lattice/CosineProbe.lean) constructs a smooth dispersion with a nonzero coefficient at any prescribed nonzero frequency. These facts give the two directions of Corollary 8.

[GenericSea](Lattice/GenericSea.lean) treats the Fourier transform along a ray as an entire function. Its value at the origin is the volume of the sea. This gives finitely many zeros per displacement over the admissible range of dilations. A single failed displacement therefore leaves only finitely many possible passing dilations.

For an ellipsoid, [BallSection](Lattice/BallSection.lean) reduces the coefficients along each lattice line to Fourier samples of the section volume of a ball. A proper subgroup of visible indices would give the periodized section volume a period strictly between zero and one by [CapFourier](Lattice/CapFourier.lean). [CapFold](Lattice/CapFold.lean) rules this out by comparing the two endpoints, even if they coincide modulo one. [EllipsoidModes](Lattice/EllipsoidModes.lean) transfers the integer generators to the tangent lattices.

## The common cut in Section 10

[RowWords](Lattice/RowWords.lean) counts triples $010$ and $101$ at each spacing, even after some sites are excluded. [RowSigns](Lattice/RowSigns.lean) and [RowTurns](Lattice/RowTurns.lean) realize these patterns on a smooth boundary. At step $h$, the total reversal count is $2N_L(h)-N_L(2h)$. [RowRate](Lattice/RowRate.lean) iterates this identity at doubled steps to bound the exit excess for every horizontal displacement. [RowGap](Lattice/RowGap.lean) sums their Fourier weights. In [RowFailure.common](Lattice/RowFailure.lean) the domain and both sequences are chosen before the Fermi sea, test or cooling schedule.

## Sampling identities

[Crystal.lean](Lattice/Crystal.lean) formalizes exact sampling identities and the variance part of the displacement criterion in [Crystal.tex](../source/Crystal.tex). All statements work in arbitrary finite dimension when a Euclidean lattice is needed.

| Theorem | Corresponding step in the paper |
| --- | --- |
| `varianceTrace_sub_bulk_eq_crossings`, `varianceTrace_eq_crossings` | The variance trace from equation `def:Q` equals the sum of squared kernel coefficients times the number of sites that leave the sample under each displacement. The first theorem allows a bulk term. The second takes the zero-temperature normalization from the projection as a hypothesis. |
| `finiteSamples_of_bounded` | A bounded region admits one finite set of possible sample sites valid for every shift in that cell. |
| `shiftCrossings_integral`, `finiteCrossings_integral` | The averaging step following equation `eq:count`, applied to displacement counts. Their shift average is exactly the volume of the part of the region that leaves under translation. |
| `averaged_varianceTrace_sub_bulk` | Combines the preceding identities to give the exact shift-averaged variance trace as a sum of squared kernel coefficients times continuum overlap deficits. This requires square summability and Hermitian symmetry of the specified kernel. |
| `weightedDefect_tendsto`, `weightedDefect_tendsto_zero_iff` | The limiting sum and zero criterion for variance in equations `eq:variance` and `eq:extra`. The theorems take a summable bound and vanishing negative parts as explicit hypotheses for the signed weighted defects. Only displacements with nonzero weight enter the criterion. |
| `renyiTwo_bounds` | The scalar comparison used after equation `eq:positiveR`, at Rényi order two. On the full spectral interval the test lies between two and four times the variance test. |

[Sampling.lean](Lattice/Sampling.lean) connects these results for sequences of samples and zero-temperature symbols.

| Theorem | What it proves |
| --- | --- |
| `shiftMean_eq_translation_sum` | The finite-volume shift mean of variance equals the real sum of squared kernel coefficients times volume losses under lattice translations. |
| `trace_sub_mean_eq_defect` | For any area normalization, the difference between the fixed-sample variance and its shift mean is the weighted sum of the normalized signed crossing discrepancies. |
| `variance_tendsto_shiftMean_iff` | The normalized variance approaches its shift mean exactly when the crossing discrepancies vanish on the nonzero support of the limiting squared kernel. The theorem assumes pointwise convergence of those weights, bounded discrepancies in each displacement, summable domination of the weighted discrepancies, and vanishing weighted negative parts. |
| `variance_tendsto_geometric_iff` | The variance conclusion of the projected-translation criterion. It additionally assumes that the rescaled continuum volume losses converge to their projected areas and that the normalized shift mean approaches the chosen geometric expression. |

## Controlling the sign for a fixed projection

[Amplification.lean](Lattice/Amplification.lean) proves subadditivity of the number of exits $N_A(h)$, hence $N_A(mh)\le m N_A(h)$. A uniform bound on the rescaled sampling discrepancy costs only $C/m$ when applied to the longer translation. First take the size limit at fixed $m$, then let $m$ grow. This proves vanishing of the negative part from continuum first variations along the ray.

[BoundarySites.lean](Lattice/BoundarySites.lean) derives that uniform bound from the symmetric difference of two shifted samples. `boundary_criterion` gives the equivalence between variance convergence to the shift mean and convergence of the normalized counts on the support of the squared kernel. The hypotheses include the sampling rule, a uniform bound on rescaled site changes, continuum first variations, Hermitian symmetry, square summability and the projection normalization.

## Fourier multiplier and thermal variance

[Symbol.lean](Lattice/Symbol.lean) uses Haar probability on a torus with period one. The angular variable in the paper is $2\pi$ times that coordinate. The matrix entry in row $i$, column $j$ is the coefficient at $j-i$ with the negative Fourier sign. This agrees with the paper's positive sign at $i-j$.

For any measurable real occupation $0\le a\le1$, Parseval gives the total squared mass of the coefficients. Subtracting $\#\Lambda\int a(1-a)$ from the variance leaves a sum of squared coefficients times exit counts. [Gram.lean](Lattice/Gram.lean) factors the compression and its complement as Gram matrices, which puts the spectrum in $[0,1]$.

[WeightLimit.lean](Lattice/WeightLimit.lean) proves that almost everywhere convergence of occupations gives convergence of their squared Fourier coefficients in absolute sum. [Surface.lean](Lattice/Surface.lean) applies this to the discrepancy from the shift mean. [Cooling.lean](Lattice/Cooling.lean) treats the Fermi function at nonnegative temperatures tending to zero, including zero on any subsequence. The energy is measurable and its Fermi level has zero measure. The general variance criterion assumes a uniform normalized discrepancy bound and continuum first variations along each lattice ray.

## Convex samples

Let $S$ be a bounded open convex set containing a closed ball of radius $R>1$ in the maximum norm. Write $N_\theta(h)$ for the number of exits in a lattice sample of $S$ and $V_S(h)$ for the continuum volume lost in displacement $h$. For every shift in the unit cell, [Sandwich.lean](Lattice/Sandwich.lean) proves

$$
(1-R^{-1})^d V_S(h) \le N_\theta(h) \le (1+R^{-1})^d V_S(h).
$$

The proof in [LastSite.lean](Lattice/LastSite.lean) maps the last occupied site along each lattice line to a last occupied site of a larger sample. It works for nonprimitive displacements. Averaging the enclosing and enclosed samples uses the exact cell identity. [Relative.lean](Lattice/Relative.lean) sums the inequality with nonnegative Fourier weights. The same factors bound bulk-subtracted variance in terms of its shift average.

[Rescale.lean](Lattice/Rescale.lean) and [ConvexSample.lean](Lattice/ConvexSample.lean) construct the finite samples of $LD$ and prove convergence of the normalized counts to the directional derivative of volume loss. For any nonempty bounded open convex $D$, any $L_n\to\infty$, any sequence of shifts, and occupations converging almost everywhere, the bulk-subtracted variance differs from its shift mean by $o(L_n^{d-1})$. There is no assumed bound on unstable sites in this result. The proof uses the [convex first variation](../../fermi-gas/lean/Continuum/FirstVariation.lean).

## Two terms at zero temperature

[Appendix A](../source/variance.tex) applies the relative sampling bound to the actual matrix trace. [Atoms.lean](Lattice/Atoms.lean) and [Angular.lean](Lattice/Angular.lean) construct the discrete measure of squared Fourier coefficients in angular coordinates. [Wrapped.lean](Lattice/Wrapped.lean) and [Momentum.lean](Lattice/Momentum.lean) compare torus and Euclidean losses on a neighbourhood of zero. The comparison uses the positive distance of the convex sea from the faces of its period cell. [UniformVariance.lean](Lattice/UniformVariance.lean) proves that for any bounded nonempty open convex sample the trace divided by $L^{d-1}$ is $A\log L+B+O(L^{-1/3})$ with $A>0$. One error constant works for every shift, even for shifts depending on size.

[VarianceArea.lean](Lattice/VarianceArea.lean) evaluates both coefficients under the convexity and period hypotheses above. The Fourier series detects all translations around the torus. Those returns enter the finite part even for a sea contained in one period cell.

## Four separated intervals

[LogisticRigidity.determine](Lattice/LogisticRigidity.lean) classifies the symmetric probability laws for which the three products in $P(a,b,c)$ in Appendix C sum to zero for every positive gap triple. They are precisely the laws of a standard logistic variable times a nonnegative constant. The argument uses continuity of the characteristic function and requires no moments. The passage from the matrices to $P$ for entropy and fourth cumulants remains to be formalized.

## Thermal variance

[WarmVariance.lean](Lattice/WarmVariance.lean) proves the thermal variance formula for bounded open convex samples with an error of order $L^{-1/3}$ after division by the area scale. Its hypothesis `Local` asks that the squared translation increment of the occupation differ from the normal profile by at most $K\|y\|^2$ for small $y$. The error constant is independent of the temperature and shift.

[FermiDirac.lean](Lattice/FermiDirac.lean) derives `Local` for the Fermi–Dirac occupation from a chart in the energy coordinate. [ThresholdVariance.lean](Lattice/ThresholdVariance.lean) allows other threshold distributions under the stated regularity and Fourier decay hypotheses. Both theorems assume a measure on the sample normals with the prescribed projection widths. [LevelChart.exists_coordinates](Lattice/LevelChart.lean) constructs the chart for every smooth periodic dispersion with a regular zero set.

The construction exchanges a target energy with the energy of a point. In cell coordinates let $f$ denote the energy and $v$ its gradient. The map
$K(x,r)=(x+r v(x),f(x-r v(x)))$
has invertible derivative along $f(x)=r=0$. [LevelInverse](Lattice/LevelInverse.lean) gives an inverse on a uniform band. Conjugating the reflection $r\mapsto-r$ by $K$ gives an involution $H$ with $f(H(p,s)_1)=s$ and $H(p,s)_2=f(p)$. [LevelVolume](Lattice/LevelVolume.lean) proves the exact Jacobian formula on a periodic cell. [LevelCrossover.regular](Lattice/LevelCrossover.lean) combines it with the estimates for smooth windows. The result is uniform in positive temperature.

[TubeCounting.lean](Lattice/TubeCounting.lean) compares variance with its shift average along a cooling sequence. It obtains the count criterion for smooth spatial cuts without assuming convexity. [TubeExpansion.lean](Lattice/TubeExpansion.lean) gives the two-term expansion for the mean under the stated hypotheses on the periodic sea. [TubeCriterion.lean](Lattice/TubeCriterion.lean) combines these results at zero temperature. [TubeSea.lean](Lattice/TubeSea.lean) derives the required Fourier estimates and projected widths for a smooth sea strictly inside a period cell. The sample and the sea may each have several components.

[TubeAbsolute.smooth_sea_absolute](Lattice/TubeAbsolute.lean) bounds the mean absolute error in the two-term variance formula by $C L^{-1/4}$ after division by the area scale. Iterating a displacement controls undercounting for short vectors. A Gaussian estimate controls the Fourier tail. The discrepancy has mean zero over shifts, so its mean absolute value is twice the mean negative part. This argument permits exceptional shifts.

## Sampling entropy along a cooling sequence

[EntropySampling.criterion](Lattice/EntropySampling.lean) treats every bounded open window with one-sided $C^2$ boundary. Let $e$ be measurable on the momentum torus with $\{e=\mu\}$ of zero volume. Choose any $L_n\to\infty$, $\theta_n\in[0,1)^d$ and $T_n\ge 0$ tending to zero. For a fixed Rényi order $\alpha>0$, including order one, write

$$
\Delta_f(n)=L_n^{1-d}\left(Q_f(\Lambda_{L_n,\theta_n},T_n)
-\int_{[0,1)^d}Q_f(\Lambda_{L_n,t},T_n)\,dt\right).
$$

The two choices of $Q_f$ are the bulk-subtracted [finite trace](Lattice/SiteTrace.lean) and the [symmetric trace](Lattice/OuterTrace.lean). The latter adds the entropy change on removing the sample from a growing finite exterior and divides by two. The limit is independent of the exhaustion. At every positive temperature for a smooth dispersion, [WarmOperator.thermal_entropy](Lattice/WarmOperator.lean) identifies twice this limit with the trace of the entropy difference on the infinite lattice. [OuterPuritySea](Lattice/OuterPuritySea.lean) identifies both choices with the finite trace for a filled sea. [OuterVariance](Lattice/OuterVariance.lean) proves equality of the two variance observables at every temperature.

The error $\Delta_f(n)$ tends to zero exactly when the normalized number of exits in each direction $h$ tends to its projected width, for all $h$ with nonzero Fourier coefficient $p_h$ of the filled sea. The derivative of the volume lost under translation fixes the width independently of the sample. If all directional discrepancies converge to $e(h)$ and the entropy error converges, [extra_cost](Lattice/EntropySampling.lean) gives

$$
e(h)\ge0,\qquad
\lim_n\Delta_{h_\alpha}(n)\ge\lim_n\Delta_{\rm v}(n)
=\sum_h |p_h|^2 e(h).
$$

Three steps connect these pair counts to the entropy trace.

1. [SamplingCooling](Lattice/SamplingCooling.lean) controls the change in the trace on inserting one site. Only a boundary tube can change when the sampling grid moves.
2. [LayerElimination](Lattice/LayerElimination.lean) computes the response after eliminating a half-space. [TangentSign](Lattice/TangentSign.lean) proves positivity on any finite part of the boundary layer, including directions with irrational slope.
3. [WindowMean](Lattice/WindowMean.lean) averages the change over translated finite boxes. [EntropyComparison](Lattice/EntropyComparison.lean) bounds the entropy error on both sides by variance errors with arbitrarily small additive tolerance.

## The explicit zero-temperature formula

For a bounded open cut and an occupied set with one-sided $C^2$ boundaries, with the occupied set strictly inside a period cell, [ColdEntropy.two_terms](Lattice/ColdEntropy.lean) gives the shift mean through the constant term. The proof splits the entropy into a multiple of the variance and a remainder. [ColdVariance](Lattice/ColdVariance.lean) evaluates the variance including periodic returns. [ColdLimit](Lattice/ColdLimit.lean) reduces the remainder to a boundary integral, and [ColdConstant](Lattice/ColdConstant.lean) identifies the one-dimensional factor.

[ColdCriterion](Lattice/ColdCriterion.lean) gives convergence in mean absolute error, the exact exit test for a single sequence, and a lower bound on limiting excess entropy. These results hold for every positive Rényi order, including order one.

## At a fixed positive temperature

[WarmLocal](Lattice/WarmLocal.lean) and [WarmFixed](Lattice/WarmFixed.lean) give the same integral [B](Lattice/WarmBoundaryDef.lean) for both shift means after division by the area scale. For a polynomial test, each trace is a sum over closed walks. [Spitzer’s identity](Lattice/WarmWalkAverage.lean) reduces the maximum projection along each walk to the displacements of its prefixes. [Reversing a walk](Lattice/WarmOuterMean.lean) gives the corresponding exterior limit. A [Taylor estimate](Lattice/WarmOuterApprox.lean) controlled by the variance extends the result to every positive Rényi order.

The operator identities in [WarmOperatorVariance](Lattice/WarmOperatorVariance.lean) for arbitrary occupations and [WarmOperatorSea](Lattice/WarmOperatorSea.lean) for a filled sea identify the infinite-volume relative traces. The factor of two comes from the interior and exterior contributions.

## Cooling and polyhedral cuts

[CrossUniversal](Lattice/CrossUniversal.lean) and [CrossCriterion](Lattice/CrossCriterion.lean) identify the cooling correction to variance and the exact residual for samples whose normalized exit counts converge. The correction is a function of $LT$. The residual is a sum of excess exits weighted by squared Fourier coefficients of the filled sea. The construction uses [coordinates near the regular energy level](Lattice/LevelChart.lean) on the torus.

On regular open polyhedral cuts, [CrossPolyVariance](Lattice/CrossPolyVariance.lean) proves an error bound $C L^{-1/5}$ uniform over shifts. [CrossPolyWarm](Lattice/CrossPolyWarm.lean) and [CrossPolySymmetric](Lattice/CrossPolySymmetric.lean) prove both fixed-temperature entropy limits using the face measures of the cut.

[SectionCrossover](Lattice/SectionCrossover.lean) proves the all-shift estimate for smooth cuts with uniformly bounded line sections. [FacetCrossoverEnergy](Lattice/FacetCrossoverEnergy.lean) derives both temperature regimes from the regularity of the dispersion on a polyhedral cut.

## Localizing the entropy remainder

Subtract $w_\alpha=\pi^2(1+\alpha^{-1})/6$ times the number variance from either entropy observable. Both [remainders](Lattice/CropRemainder.lean) have the same limiting area coefficient at each fixed positive temperature for [smooth](Lattice/CropRemainderMean.lean) and [polyhedral](Lattice/CropRemainderPoly.lean) windows.

[CropRate](Lattice/CropRate.lean) gives a uniform power saving under one further estimate. For two end strips $X,Y$ separated by distance $r$ and a middle strip $Z$, the mixed difference

$$
q(X\cup Y\cup Z)+q(Z)-q(X\cup Z)-q(Y\cup Z)
$$

must be $O(r^{d-1-\eta})$ for some $\eta>0$ on the full box and its intersections with the sample. [CropLocalizationUniform](Lattice/CropLocalizationUniform.lean) uses this estimate at successive radii. [PatternDyadic](Lattice/PatternDyadic.lean) controls the change in the localized mean when the sample doubles and [PatternFluctuation](Lattice/PatternFluctuation.lean) controls the dependence on the shift.

For the logarithmic test, [FlowHessian](Lattice/FlowHessian.lean) gives an exact integral of squared correlations. For variance, [FlowVariance](Lattice/FlowVariance.lean) gives minus twice the squared correlation summed between $X$ and $Y$. [FlowBoth](Lattice/FlowBoth.lean) treats the symmetric trace by applying the same identity along an exhaustion of the complement.

[FlowRank](Lattice/FlowRank.lean) proves that the cost of the commutator across a rectangular cut is at most $C_{p,\sigma} r^{d-1+\sigma}$ for every $p,\sigma>0$, uniformly in temperature. Here the cost bounds the sum of the $p$-th powers of the weights in a rank-one expansion. For a dispersion with a regular level, [PropagationThermal](Lattice/PropagationThermal.lean) approximates the occupation by a quotient of two finite-range multipliers. Multiplying the commutator by the denominator restricts its range to a boundary layer. [PropagationRange](Lattice/PropagationRange.lean) uses injectivity to count dimensions without estimating the inverse of the denominator.

The companion estimate in [FlowRank.bounds](Lattice/FlowRank.lean) is [FlowCrops.Response](Lattice/FlowCrops.lean). It asks for a power saving when the weighted squared correlations are replaced by the unweighted ones times the two endpoint factors. Given that estimate, [FlowFamily](Lattice/FlowFamily.lean) gives a uniform power saving for both remainders at positive temperatures, in mean and, under the short-exit bound, at every shift.

[TiltInputs.response](Lattice/TiltInputs.lean) and [TiltRate.flat](Lattice/TiltRate.lean) reduce this comparison to estimates on a spatial cutoff and a skew generator. If the cutoff almost commutes with the occupation, a direct bound suffices. Otherwise [HilbertTransport](Lattice/HilbertTransport.lean) compares the change under a logarithmic weight with unitary conjugation. [TiltLocal](Lattice/TiltLocal.lean) puts back the sharp indicators, charging an error only where they differ from their smooth approximations. The required bounds are listed in [TiltInputs.Estimate](Lattice/TiltInputs.lean).

### Controlling pairs of nearly equal energy

[WavePhase](Lattice/WavePhase.lean) replaces the singular odd phase by a linear function on the energy strip $|e(p)-e(q)|<\tau$. Outside the strip the generator identity is exact. [WaveCone.pack](Lattice/WaveCone.lean) constructs $N$ translations along a direction transverse to the Fermi surface. For fixed $p$, at most one translate can satisfy both the energy and proximity restrictions. Integrating gives a factor $1/N$ in [WavePacking.packed](Lattice/WavePacking.lean) plus two errors. One comes from translating the spatial profile in Fourier space. The other comes from pairs far apart in momentum. [WaveFrequency](Lattice/WaveFrequency.lean) bounds the first error by the support radius and [WaveMoments](Lattice/WaveMoments.lean) supplies the moments used for the second.

[WaveData.estimate](Lattice/WaveData.lean) combines these estimates with the boundary-row bounds in [WaveEdge](Lattice/WaveEdge.lean). [BoxSmooth](Lattice/BoxSmooth.lean) averages each profile three times over a lattice box. [BoxBoth.uniform](Lattice/BoxBoth.lean) then proves the separated response for both the sample and its complement with exponent $1/(32d+64)$ at every positive temperature. The geometric hypothesis is a bound of order $H r^{d-1}$ on the number of sites where one of the three region indicators can change within distance $9H$. This exponent concerns the correlation estimate. Further losses occur in the entropy argument.

[SlabFaces](Lattice/SlabFaces.lean) covers the faces of the three rectangles. [SlabThin](Lattice/SlabThin.lean) gives a uniform tube estimate after translation and dilation, so [SlabLocal](Lattice/SlabLocal.lean) can count sites near the actual intersection with the sample. [SlabResponse](Lattice/SlabResponse.lean) supplies the response hypothesis of [FlowFamily](Lattice/FlowFamily.lean).

## Uniform entropy estimates at positive temperature

[SampleWarm.smooth and SampleWarm.poly](Lattice/SampleWarm.lean) give the positive-temperature assertion of Theorem 1. The energy is measured from the chemical potential. [SampleDirection.prediction](Lattice/SampleDirection.lean) is the entropy boundary integral plus the finite-size correction for variance multiplied by $\pi^2(1+\alpha^{-1})/6$. [SampleEstimate.Error](Lattice/SampleEstimate.lean) bounds the mean of the absolute error and, under the section hypothesis, the error at each shift. [SampleOscillation](Lattice/SampleOscillation.lean) bounds the error at any remaining shift by a constant. These results use a single power of $L$ for all $0<T\le T_0$.

## Passing to zero temperature

[CoolLaw](Lattice/CoolLaw.lean) collects the estimates and the exit criterion with one coefficient independent of the temperature cap. Write $F(T)$ for the difference of the warm entropy and weighted variance boundary integrals. At each fixed size, [CoolTrace](Lattice/CoolTrace.lean) controls how much the trace changes on cooling. [CoolSample](Lattice/CoolSample.lean) and the positive-temperature estimate give a comparison with the zero-temperature shift mean $m(L)$ of the same difference,

$$
|m(L)-F(T)|\le C L^{-\delta}+K L^n T^p .
$$

[CoolLimit](Lattice/CoolLimit.lean) first fixes a large $L$ to show that $F(T)$ is Cauchy. Choosing $L=T^{-p/(n+\delta)}$ for $0<T\le1$ then gives the power $p\delta/(n+\delta)$ in temperature. [CoolEndpoint](Lattice/CoolEndpoint.lean) transfers the size estimate to $T=0$. [CoolEntropy](Lattice/CoolEntropy.lean) restores the variance contribution and [CoolCriterion](Lattice/CoolCriterion.lean) gives both the single-sequence test and the extra area inequality.

## The explicit entropy correction

[PulseLaw.smooth and PulseLaw.poly](Lattice/PulseLaw.lean) use the same coefficient for both entropy traces, at every positive Rényi order. It is the leading variance coefficient times $\pi^2(c_{h_\alpha}-w_\alpha c_{f_{\rm v}})$.

The proof first removes the jump across the Fermi level. [PulseBounds](Lattice/PulseBounds.lean) gives exponential tails for the difference and a quadratic bound near equal energies. [PulseIntegral](Lattice/PulseIntegral.lean) proves absolute convergence after subtraction. [PulseConstant](Lattice/PulseConstant.lean) identifies the difference of the two finite parts.

For a fixed rescaled displacement, [PulseExterior](Lattice/PulseExterior.lean) proves convergence to an integral over the regular level. [PulseNormal](Lattice/PulseNormal.lean) integrates the limiting profile, including directions of zero normal speed. [PulseRay](Lattice/PulseRay.lean) supplies a common integrable bound. [PulseBoundary](Lattice/PulseBoundary.lean) then identifies the limit of the original boundary integrals.

## The two sampling estimates

[EdgeLaw.theorem_one](Lattice/EdgeLaw.lean) starts with the periodic dispersion and chemical potential. It constructs the energy chart and the normal measures for both classes of spatial window. [EdgeSampling.Estimate](Lattice/EdgeSampling.lean) gives both error bounds with common constants for the two observables at each fixed test and temperature cap. [EdgeFormula](Lattice/EdgeFormula.lean) expresses the prediction using $b_f$, $c_f$, two directional finite parts and the angular logarithm. The spatial normal measure is half of surface area. On the momentum side the half-area measure is also divided by the volume of a period cell.

[EdgeGap](Lattice/EdgeGap.lean) compares the logistic variance profile to a Cauchy kernel of scale $1/(2\pi)$. Their difference has an [absolutely integrable double integral](Lattice/EdgeExchange.lean). [EdgeWindow](Lattice/EdgeWindow.lean) evaluates it and [EdgeVariance.formula](Lattice/EdgeVariance.lean) obtains $c_{f_{\rm v}}=(1+\gamma)/\pi^2$.

## The tangent-layer formula

[RootCost.regular_layers](Lattice/RootCost.lean) proves the conditional-increment formula in Theorem 2 for smooth cuts. Fix a sequence of sizes and shifts. A single subsequence and a finite measure on pairs of boundary points and binary configurations work for every cooling rate, every positive Rényi order, both entropy observables and variance. The order compares normal heights and breaks ties lexicographically.

The Lean proof starts by [cancelling the common interior](Lattice/RootOrder.lean) of a prescribed sample and a uniformly shifted reference. This leaves a finite measure on the sites that can change. [RootWeights](Lattice/RootWeights.lean) averages over thresholds of a continuous weight to control the error from changing the insertion order locally. [RootSelect](Lattice/RootSelect.lean) then permits a measurable choice of order in the weak limit. This step allows atoms at tied heights.

[RootReference.full](Lattice/RootReference.lean) shows that the reference fills or empties each tied layer as a whole. At an occupied root the [remaining cost](Lattice/RootIdentity.lean) is the cost of insertion into the occupied strict past minus the cost for the complete past. [RootTransfer](Lattice/RootTransfer.lean) identifies this integral with the discrepancy from the cooling formula.

## Tangencies and rotations

[CrystalLaw.theorem_two](Lattice/CrystalLaw.lean) combines Theorems 1 and 2 with one choice of energy coordinates and area measure. For polyhedra, the uniform estimate gives the limit at every shift. For smooth cuts, [TangentLaw.all_shifts](Lattice/TangentLaw.lean) only requires that the nonzero lattice directions in the Fourier support be tangent on sets of surface area zero.

To see why, let $N(h)$ count exits under translation by $h$. [TangentPath](Lattice/TangentPath.lean) counts paths that leave a set and return, or enter and leave it. For steps $i$ and $j$ the total is $N(i)+N(j)-N(i+j)$. Take $i=kh+v$ and $j=kh-v$. After shift averaging and passage to the limit, the bound becomes the second difference of the projected width. It tends to zero as $k$ grows when the surface has no positive-area ties in direction $h$. [TangentNull](Lattice/TangentNull.lean) uses this for every $v$ to rule out a nonconstant reference pattern on such a tie. [TangentExit](Lattice/TangentExit.lean) then gives the projected width at the prescribed shifts.

[RotationDirections](Lattice/RotationDirections.lean) removes a single Haar-null set of rotations for all nonzero lattice directions. [RotationWidth](Lattice/RotationWidth.lean) identifies the widths of the rotated cut by differentiating its translation losses at zero. Thus the full-measure set in [RotationLaw.almost_every](Lattice/RotationLaw.lean) is independent of the dispersion, order, shifts and cooling rate.

## Which tangencies can contribute?

For each nonzero integer vector $b$, let $A_b$ be the area of the boundary points with normal parallel to $b$, counting both signs. [RationalSampling.criterion](Lattice/RationalSampling.lean) sharpens the test in Theorem 2. The geometric formula is valid along a cooling sequence if and only if the normalized exit counts tend to the projected areas for all displacements in

$$
\{h\in\mathbb Z^d\setminus\{0\}:p_h\ne0\}
\ \cap\ \bigcup_{b\in\mathbb Z^d\setminus\{0\},\, A_b>0} b^\perp .
$$

In three dimensions a cylinder illustrates the difference. The axial direction is tangent along the entire lateral surface, yet each fixed normal occurs there only on a line. The lateral surface adds no direction to the union above. A flat end cap would contribute its normal.

Two steps give the reduction.

1. For an ordered binary pattern, at most one height can contain both occupied and vacant sites. [LayerPacking](Lattice/LayerPacking.lean) moves that split layer to $N$ distinct nearby heights. The resulting sets are disjoint and each uses at least the original mass in the finite measure of active sites. If the heights were dense, this would hold for arbitrarily large $N$. [LayerHeights](Lattice/LayerHeights.lean) makes the choice of a small step measurable and proves that almost every split layer has a cyclic group of heights. Its normal is therefore parallel to an integer vector.
2. [LayerSlice](Lattice/LayerSlice.lean) takes successive limits of second differences of projected widths. This restricts the width integral to the normals perpendicular to an entire finite family of lattice steps. Choosing steps that span $b^\perp$ leaves just the two signs of $b/\|b\|$. [LayerOrthogonal](Lattice/LayerOrthogonal.lean) and [LayerSupport](Lattice/LayerSupport.lean) rule out a contribution when that pair has zero area.

The geometric condition also appears in [Kim, Lee and Shahgholian’s work on oscillatory surface integrals](https://www.aimsciences.org/article/doi/10.3934/dcds.2019234). The proof here uses the ordered lattice configurations and exit counts directly.

## Fixed lattice phase

[Failure.theorem_three](Lattice/Failure.lean) constructs a bounded, connected open window with smooth boundary. Along one sequence of integer dilations the constant term agrees with the shift average. Along another it exceeds that prediction by at least $|p_{(1,0)}|^2/20$. The same two sequences work for variance and all positive Rényi orders. [BadUniversal](Lattice/BadUniversal.lean) chooses the window and both sequences before the test and the sea are specified.

[PolyEntropy.uniform_vanishing](Lattice/PolyEntropy.lean) proves uniform agreement with the shift average for regular open windows whose boundary lies in finitely many hyperplanes, along every cooling sequence.
