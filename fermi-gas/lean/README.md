# Continuum Fermi entropy in Lean

[Paper](../Fermi-gas-area-term.pdf) · [Guide](../README.md) · [Verification](../../VERIFICATION.md)

The two statements of Theorem 1 use the same coefficients. The operator version constructs the boundary charts from the geometric hypotheses.

Run `python3 verify_proofs.py --result continuum` from the repository root.

## Main entropy expansion

[SmoothEntropy.theorem_one and SmoothEntropy.operator](Continuum/SmoothEntropy.lean) prove the surface formula in Theorem 1. The first statement works for any admissible graph partitions. The second constructs them and identifies a unique operator trace. [IntervalArea.expansion](Continuum/IntervalArea.lean) gives an equivalent form. For bounded measurable windows $D,\Gamma$ with one-sided C² boundaries in dimension $d=n+1$, and every fixed positive Rényi order $\alpha$, the entropy trace divided by $L^n$ has the expansion

$$
A_\alpha\log L+\pi^2b_\alpha B_V
+(2\pi)^{-n} k_\alpha\,M+O(L^{-\epsilon}),\qquad \epsilon>0.
$$

Here $A_\alpha=\pi^2 b_\alpha A_V$, $b_\alpha=(1+\alpha^{-1})/6$, and $A_V,B_V$ are the two geometric coefficients of the variance. $M$ is the integral of the absolute inner product of the two boundary normals against the two half-area normal measures, one for each window. The theorem uses finite graph partitions to construct the boundary measures. [GraphVariance.chart](Continuum/GraphVariance.lean) proves that these partitions exist under the smoothness assumption.

[IntervalValue.explicit](Continuum/IntervalValue.lean) proves $k_\alpha=c_\alpha-b_\alpha(1+\gamma_{\mathrm E})$, where $c_\alpha$ is the [integral in Appendix A](Continuum/ChordEntropyConstant.lean). [ChordEntropy.paper_one_limit](Continuum/ChordEntropyContinuity.lean) identifies its continuous limit at order one. [IntervalExcess.limit](Continuum/IntervalExcess.lean) proves that the entropy of $(0,t)$ with occupied momentum interval $(-1,1)$, minus $\pi^2b_\alpha$ times its number variance, converges to $k_\alpha$ as $t\to\infty$. [UniversalExcess.rigidity](Continuum/UniversalExcess.lean) proves that the same scalar determines the geometric correction for every pair of smooth windows. [BallCalibration.scalar_eq](Continuum/BallCalibration.lean) and [IntervalArea.normalization](Continuum/IntervalArea.lean) prove its normalization in higher dimensions.

The proof uses exact variance subtraction and the following formal estimates.

- [GraphAtlas.mixed_entropy](Continuum/GraphAtlas.lean) gives a uniform power bound on the mixed trace difference of entropy minus $\pi^2b_\alpha$ times variance for three disjoint windows with bounded translation variation and a positive gap between the marked windows. The conditioning window can touch them.
- [ExcessLimit.expansion](Continuum/ExcessLimit.lean) proves translated-box localization, convergence of its boundary coefficient and the power remainder. [GraphVariance.expansion](Continuum/GraphVariance.lean) gives the two-term variance expansion on the same class of smooth windows, with error $O(L^{-1/3})$ after area normalization.
- [IntervalShells.summable](Continuum/IntervalShells.lean) gives a uniform power estimate on the summed dyadic resolvent residual for the specified one-dimensional separated interval families, including a variable-width marked interval. This is an ingredient for explicit evaluation of the interval constant.
- [IntervalResponse.localization](Continuum/IntervalResponse.lean) recovers the centered finite-interval spectral trace from the interior and exterior sides separately. [IntervalHalf.strong](Continuum/IntervalHalf.lean) constructs the limiting half-line operator. [HalfOccupation.estimate](Continuum/HalfOccupation.lean) gives the power estimate below.
- [IntervalOscillation.estimate](Continuum/IntervalOscillation.lean) evaluates the average of an oscillatory integral over radii from $R$ to $2R$. Subtracting the response at a reference field cancels the linear term of the sine. The averaged integral differs from the [hyperbolic integral](Continuum/ChordProfile.lean) by at most $C(1+|v|+v^2)/\sqrt{R}$. The pointwise estimate below suffices for the proof of Theorem 1.

## Interval calibration

On the occupied frequency interval $(-1,1)$, let $K_X$ denote the compressed Fourier projection associated with the spatial set $X$. Write $H=K_{[0,\infty)}$, $z=e^v-1$ and $\Phi_v(t)=(1+z)t/(1+zt)$. Define

$$
J_R(v)=\operatorname{Tr}\big[\Phi_v(K_{[0,2R)})-K_{[0,2R)}\big],
\quad P_R(v)=\operatorname{Tr}\big[K_{[-R,R)}(\Phi_v(H)-H)\big].
$$

For some $k,C>0$, every $R\ge1$ and every real $v$, the [half-line estimate](Continuum/HalfOccupation.lean) gives

$$
\left|J_R(v)-vJ_R(1)-2\big(P_R(v)-vP_R(1)\big)\right|
\le C R^{-k}(1+|z|+e^{-v})^8.
$$

[HalfIdentity.identity](Continuum/HalfIdentity.lean) proves $\Phi_v(H)=U_v^*HU_v$, where $U_v$ multiplies by $\exp\!\big(iv\log((1+p)/(1-p))/(2\pi)\big)$. The proof computes $H-H^2$ by integrating over the complement of the occupied band. Differentiating the conjugated operator and applying [uniqueness for the resulting equation](Continuum/HalfFlow.lean) gives the identity.

[HalfBoundary.identity](Continuum/HalfBoundary.lean) evaluates $2(P_R(v)-vP_R(1))$ as a real oscillatory integral. Its difference from the limiting profile is at most $(660/\pi^2)(1+|v|+v^2)R^{-1/8}$ for every $R\ge1$ by [ChordPoint.estimate](Continuum/ChordPoint.lean). This exponent applies to the oscillatory integral. The full entropy theorem asserts a positive exponent that can depend on the order and the two regions.

[IntervalCalibration.identity](Continuum/IntervalCalibration.lean) transfers the resolvent estimate to entropy after subtracting the variance term. The linear ambiguity in the field cancels. [ChordEntropy](Continuum/ChordEntropy.lean) evaluates the entropy integral and [ChordEuler](Continuum/ChordEuler.lean) supplies the Euler constant in the variance integral.

## Geometric finite part

The [area-term paper](../Fermi-gas-area-term.pdf) splits the entropy into a classical ray functional and a local quantum contribution. The formalized geometric argument starts with a bounded directional deficit $D(t)$ and an estimate $\lvert D(t)-tV\rvert\le C t^2$ for $0<t\le1$. The corresponding finite part is

$$
T=\int_0^\infty \frac{D(t)-tV\,\mathbf 1_{\{t<1\}}}{t^2}\,dt.
$$

The Lean estimate gives an explicit error $C/L$ for the unaveraged direction and $C\mu(\mathrm{univ})/L$ when averaging over a finite measure $\mu$ on the directions.

| Source in the paper | Lean theorem | What is checked |
| --- | --- | --- |
| [The geometric finite part](../source/abox.tex) | `Continuum.RayDeficit.integrable_centered` and `finitePart_eq_strict_cutoff` | Absolute convergence of the centered ray integral and equality for open and closed unit cutoffs. |
| [Expansion of the ray functional](../source/abox.tex) | `Continuum.RayDeficit.scaled_cutoff_error` and `normalized_geometric_error` | Area normalization and subtraction of the directional logarithm, with the explicit error bounds above. Joint measurability and uniform deficit bounds suffice to integrate over directions. |
| [Convex chord contribution](../source/abox.tex) | `Continuum.RayDeficit.intervalDeficit_eq` and `overlap_finitePart` | The Lebesgue volume lost by an interval at displacement $t\ge0$ is $\min(t,\ell)$. Its finite part is exactly $1+\log\ell$, including $0<\ell<1$. |
| [Integrating over sections](../source/abox.tex) | `Continuum.Chords.chord_absolute_bound`, `finitePart_eq_integral`, `overlap_finitePart_eq_integral` | Each chord has absolute ray integral at most $1+\lvert\log\ell\rvert$. A measurable family with integrable log lengths therefore has a finite part equal to the transverse integral of $1+\log\ell$. The proof accepts literal Lebesgue overlap deficits from measurable interval endpoints. |
| [Averaging over directions](../source/asum.tex) | `Continuum.Chords.finitePart_nonnegative_length` and `average_finitePart_nonnegative_length` | Empty sections contribute zero. For jointly measurable lengths whose logarithms are integrable on a product of finite measures, the result integrates over directions and the occupied transverse sections, which may vary with direction inside the common parameter space. |
| [Logarithmic chord integrability](../source/acal.tex) | `Continuum.ShortChords.homothety_length_lower`, `convex_linear_tail`, `integrableOn_log_section_length` | An interior vertical chord gives a lower bound on lengths in homothetic contractions of the projection. Haar volume scaling bounds the measure of short chords by a constant times their length threshold. Cavalieri's formula then proves logarithmic integrability of actual Lebesgue section lengths of an open convex set with bounded height and a finite-volume projection. |

## From translated volume to the chord formula

[ConvexDeficit.lean](Continuum/ConvexDeficit.lean) turns a linear bound on short chords into a quadratic remainder. [Slicing.lean](Continuum/Slicing.lean) starts with the measure of the points that leave the body under translation. It proves `interval_loss`, then `slice_loss` by integration over transverse coordinates.

For a convex open set in $V\times\mathbb R$ with bounded height, finite transverse projection $P$ and an interior segment of length $b>0$ in the translation direction, `vertical_expansion` gives, for $L\ge 1$,

$$
\left|\int_{1/L}^\infty\frac{D(t)}{t^2}\,dt
-|P|\log L-\int_P(1+\log\ell(y))\,dy\right|
\le\frac{(\dim V+1)|P|}{bL}.
$$

Here $\ell(y)$ is the actual length of the section. The chord identity above uses a fixed direction in split coordinates.

## A uniform estimate in all directions

[Translates.lean](Continuum/Translates.lean) proves that the volume of $n+1$ successive translates of an open convex body $S$, spaced by $v$, is $|S|+nD_S(v)$. Here the volume is that of their union and $D_S(v)$ is the volume lost under translation. Dividing by $n$ proves monotonicity of $D_S(v)$ for nested convex bodies.

[Dilation.lean](Continuum/Dilation.lean), [Overlap.lean](Continuum/Overlap.lean) and [Subdivision.lean](Continuum/Subdivision.lean) compare each step of a fine subdivision with a contracted copy of $S$ inside the overlap. For an open convex set of finite volume containing a closed ball of radius $b>0$, [FirstVariation.lean](Continuum/FirstVariation.lean) proves, for $\|v\|\le1$ and $t>0$,

$$
V_S(v)=\lim_{s\downarrow0}D_S(sv)/s=\sup_{s>0}D_S(sv)/s,\qquad
0\le tV_S(v)-D_S(tv)\le ((d+1)/b)^2 |S|\,t^2 .
$$

[BodyRays.lean](Continuum/BodyRays.lean) proves measurability and integrates the expansion over any finite measure on directions in the unit ball. The normalized cutoff error is bounded by $((d+1)/b)^2 |S|$ times the total directional mass divided by $L$. The leading coefficient is expressed as a first variation. For smooth boundaries [GraphArea.lean](Continuum/GraphArea.lean) constructs the normal measure by integrating the graph surface Jacobian, and [ProjectedArea.models](Continuum/ProjectedArea.lean) identifies its cosine transform with the first variation.

## Number variance for two convex bodies

[Appendix B](../source/avariance.tex) treats the squared Fourier kernel integrated over a cut and its complement. [CountKernel.lean](Continuum/CountKernel.lean) converts this integral to a pairing of two finite measures. [NumberVariance.lean](Continuum/NumberVariance.lean) proves symmetry under exchange of the two bodies. Its theorem `bounded` proves that for nonempty bounded open convex bodies in dimension at least one,

$$
L^{1-d} V(LD,\Gamma)=A\log L+B+O(L^{-1/3}),\qquad A>0.
$$

[CosineLaw.lean](Continuum/CosineLaw.lean) gives the expansion for any two finite measures whose cosine deficits satisfy the two bounds in Appendix B. An estimate on changing the two scales separately makes the remaining errors summable. [PositiveLoss.lean](Continuum/PositiveLoss.lean) and [FirstMoment.lean](Continuum/FirstMoment.lean) prove positivity by bounding the truncated first moment from below.

## Identifying the coefficients

[NormalMeasure.lean](Continuum/NormalMeasure.lean) constructs a measure on the unit sphere by projecting frequency vectors to directions and weighting them with a Gaussian cutoff. Weak compactness gives a limit whose cosine transform is the first variation. This supplies the measure used in [VarianceArea.lean](Continuum/VarianceArea.lean) for every nonempty bounded open convex body.

[PairedExpansion.lean](Continuum/PairedExpansion.lean) compares each spectrum with a mixture of Cauchy measures on lines. The linear terms cancel when taking the differences. The resulting area coefficient combines both finite parts with an angular term $a(\gamma_{\rm E}-1+\log a)$ for $a=|u\cdot v|$, taken to be zero at $a=0$. Any two representing measures give the same expansion.

## The compressed Fourier operator

[FourierTrace.lean](Continuum/FourierTrace.lean) constructs the restricted Fourier map $A$ from the cut to the occupied sea. For $C=A^*A$, the diagonal sum of $C-C^2$ in any Hilbert basis equals the variance integral. [TraceExpansion.lean](Continuum/TraceExpansion.lean) gives both terms for this sum.

[FermiSpectrum.lean](Continuum/FermiSpectrum.lean) provides an eigenbasis for every bounded measurable pair. Finite-rank approximations from the exponential series control every positive power of the eigenvalues. [RenyiTrace.lean](Continuum/RenyiTrace.lean) constructs the entropy operator and proves that its diagonal sum is finite and basis independent. [FourierDuality.lean](Continuum/FourierDuality.lean) matches the positive eigenvalues by squared overlaps and shows that exchanging the two sets preserves this sum.

[EntropyGrowth.lean](Continuum/EntropyGrowth.lean) bounds the entropy below by the variance and above by $4\alpha/(\alpha-1)$ times the variance when $\alpha>1$. The lower bound holds for every positive order.

## Thermal variance

[WarmComparison.lean](Continuum/WarmComparison.lean) compares two spectral measures via a quadratic error in their cosine increments. [ThermalPair.lean](Continuum/ThermalPair.lean) transfers the estimate to the excess variance. [ThermalKernel.lean](Continuum/ThermalKernel.lean) computes the correction along normal rays, and [BoundaryMoment.lean](Continuum/BoundaryMoment.lean) gives the first moment by a cosine integral. These estimates also enter the lattice formula.

[ThresholdBand.lean](Continuum/ThresholdBand.lean) proves the quadratic increment bound for a random threshold under a change of variables near the zero level. [LogisticLaw.lean](Continuum/LogisticLaw.lean) supplies the Fermi–Dirac distribution. [LogisticWindow.lean](Continuum/LogisticWindow.lean) identifies the multiplier on the normal rays.
