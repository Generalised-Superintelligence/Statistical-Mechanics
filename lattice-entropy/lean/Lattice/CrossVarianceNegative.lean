module

public import Lattice.CrossVarianceMean

/-!
# Uniform lower bounds on the smooth-cut sampling error
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Continuum.Dilation Continuum.Cosine Continuum.Directions
open Continuum.ScaleSpectrum Continuum.SpectralBody Continuum.WarmComparison
open Lattice.TubeAbsolute
namespace Lattice.CrossVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ] {M H K R : ℝ}

theorem total_weight_le (ha : Occupation a) : (∑' h, weight (coeff a) h) ≤ 1 := by
  rw [(parseval ha).tsum_eq]
  have v := integral_mono ha.square (integrable_const (1:ℝ)) (fun t =>
    pow_le_one₀ (ha.bounds t).1 (ha.bounds t).2)
  simpa using v

/-- A uniform envelope suffices for a power bound on the negative
sampling discrepancy, even at variable positive temperature. -/
theorem aggregate_negative (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (model : Models (angular (region D)) τ M) (Hpos : 0 ≤ H) (p : 1 ≤ R)
    (ha : Occupation a) (env : Envelope (spectrum a) K) {θ : d → ℝ}
    (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (R • D) (sites bnd R θ) (areaInv d R) h| ≤ H) :
    -(areaInv d R * (excess a (sites bnd R θ) - Surface.average a (sites bnd R))) ≤
      ((H+3*M) + (H/tailUnit)*linearCost (EuclideanSpace ℝ d) K)/R^(1/4:ℝ) := by
  let t := R^(1/4:ℝ)
  let w := weight (coeff a)
  let Df := crossingDefect (R • D) (sites bnd R θ) (areaInv d R)
  let g := fun h : d → ℤ => gaussianTail t (vec h)
  have tp : 0 < t := by unfold t; positivity [zero_lt_one.trans_le p]
  have sq : Summable w := (parseval ha).summable
  have wp (h : d → ℤ) : 0 ≤ w h := Complex.normSq_nonneg _
  have summableD : Summable fun h => w h * Df h := by
    apply (sq.mul_right H).of_norm_bounded
    intro h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp h)]
    exact mul_le_mul_of_nonneg_left (sampleBound h) (wp h)
  have summableG : Summable fun h => w h * g h := by
    refine sq.of_norm_bounded ?_
    intro h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp h),
      abs_of_nonneg (gaussianTail_range t (vec h)).1]
    exact mul_le_of_le_one_right (wp h) (gaussianTail_range t (vec h)).2
  have normbound : ∀ h, -(w h * Df h) ≤
      (H+3*M)/t * w h + H/tailUnit * (w h * g h) := by
    intro h
    have est := mul_le_mul_of_nonneg_left
      (all_negative D op bnd τ model Hpos p (sites bnd R θ) sampleBound h) (wp h)
    rw [mul_neg] at est
    exact est.trans_eq (by unfold t w g; ring)
  have pos := zero_lt_one.trans_le p
  rw [Surface.discrepancy (R • D) (op.smul₀ pos.ne').measurableSet
    (bnd.smul₀ R).measure_lt_top (sites bnd R) (sampled bnd R) ha]
  change -(∑' h, w h * Df h) ≤ _
  rw [← tsum_neg]
  have sR : Summable fun h => (H+3*M)/t * w h + H/tailUnit * (w h * g h) :=
    (sq.mul_left _).add (summableG.mul_left _)
  refine (summableD.neg.tsum_le_tsum normbound sR).trans ?_
  rw [Summable.tsum_add (sq.mul_left _) (summableG.mul_left _),tsum_mul_left,tsum_mul_left]
  let _ : IsFiniteMeasure (spectrum a) := Atoms.finite ha
  have heatEq : (∑' h, w h * g h) = Continuum.HeatTransfer.tail (spectrum a) t⁻¹ := by
    unfold Continuum.HeatTransfer.tail
    have cont : Continuous (gaussianTail (d := d) t) := by unfold gaussianTail heat; fun_prop
    have bounded (x : EuclideanSpace ℝ d) : |gaussianTail t x| ≤ 1 := by
      rw [abs_of_nonneg (gaussianTail_range t x).1]
      exact (gaussianTail_range t x).2
    exact (Atoms.evaluate ha cont bounded).symm
  have tail := Continuum.WarmComparison.control env t⁻¹ (inv_nonneg.mpr tp.le)
  rw [heatEq]
  refine (add_le_add (mul_le_mul_of_nonneg_left (total_weight_le ha)
    (by positivity [model.nonneg]))
    (mul_le_mul_of_nonneg_left tail (div_nonneg Hpos tailUnit_pos.le))).trans_eq ?_
  unfold t
  ring

/-- The ordinary pointwise discrepancy is uniformly bounded for every
shift in the cell, without any Fourier regularity requirement. -/
theorem bounded_shift (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (Hpos : 0 ≤ H) (p : 1 ≤ R) (ha : Occupation a) {θ : d → ℝ}
    (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (R • D) (sites bnd R θ) (areaInv d R) h| ≤ H) :
    |areaInv d R * (excess a (sites bnd R θ) - Surface.average a (sites bnd R))| ≤ H := by
  have pos := zero_lt_one.trans_le p
  rw [Surface.discrepancy (R • D) (op.smul₀ pos.ne').measurableSet
    (bnd.smul₀ R).measure_lt_top (sites bnd R) (sampled bnd R) ha]
  let w := weight (coeff a)
  let f := crossingDefect (R • D) (sites bnd R θ) (areaInv d R)
  have B (h : d → ℤ) : |w h * f h| ≤ w h * H := by
    have wp : 0 ≤ w h := Complex.normSq_nonneg _
    rw [abs_mul,abs_of_nonneg wp]
    exact mul_le_mul_of_nonneg_left (sampleBound h) wp
  have ws := (parseval ha).summable.mul_right H
  have fs : Summable (fun h => ‖w h * f h‖) :=
    ws.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => by rw [Real.norm_eq_abs]; exact B h)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm fs).trans ((fs.tsum_le_tsum (fun h => ?_) ws).trans ?_)
  · rw [Real.norm_eq_abs]
    exact B h
  · rw [tsum_mul_right]
    exact mul_le_of_le_one_left Hpos (total_weight_le ha)

end Lattice.CrossVariance
