module

public import Thermal.Cuts
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Euclidean distances lie in the cut cone

Integrate threshold cuts on the line, then average the one-dimensional
result against a compactly supported radial weight. Rotation invariance is
proved by reflecting one vector onto another of the same norm.
-/

public section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Thermal.Cuts
variable {ι : Type*} [Fintype ι]

private lemma integrate {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (a : ι → ι → ℝ) (f : ι → ι → E → ℝ)
    (h : ∀ i j, Integrable (f i j) μ)
    (test : ∀ x, 0 ≤ ∑ i, ∑ j, a i j * f i j x) :
    0 ≤ ∑ i, ∑ j, a i j * ∫ x, f i j x ∂μ := by
  have hi (i j) := (h i j).const_mul (a i j)
  have hh : 0 ≤ ∫ x, ∑ i, ∑ j, a i j * f i j x ∂μ := integral_nonneg test
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)] at hh
  simpa only [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul] using hh

private def gap (x y : ℝ) : ℝ → ℝ := (Ioc (min x y) (max x y)).indicator 1

private lemma length_gap (x y : ℝ) : ∫ t, gap x y t = |x-y| := by
  unfold gap
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem line (x : ι → ℝ) : CutCone (fun i j => |x i - x j|) := by
  intro a ha
  simp_rw [← length_gap]
  apply integrate (μ := volume) a (fun i j => gap (x i) (x j))
  · intro i j
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  intro t
  let s := fun i => decide (x i < t)
  have id (i j) : 1 - pair s i j = 2 * gap (x i) (x j) t := by
    simp only [pair, sign, s, gap, indicator, mem_Ioc, Pi.one_apply, decide_eq_true_eq]
    split_ifs <;> simp_all only [min_lt_iff, le_max_iff] <;> grind
  have h := ha s
  simp_rw [id, ← mul_assoc, mul_comm _ (2:ℝ), mul_assoc, ← Finset.mul_sum] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def project (v u : E) := max 0 (2 - ‖u‖) * |⟪u,v⟫|

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma proj_cont (v : E) : Continuous (project v) := by
  unfold project
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
private lemma proj_compact (v : E) : HasCompactSupport (project v) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
  intro u h
  simp only [mem_closedBall, dist_zero_right, not_le] at h
  simp [project, max_eq_left (show 2 - ‖u‖ ≤ 0 by linarith)]

private lemma proj_int {x y : E} (h : ‖x‖ = ‖y‖) :
    ∫ u, project x u = ∫ u, project y u := by
  let F := (ℝ ∙ (x-y))ᗮ.reflection
  have eq : F x = y := Submodule.reflection_sub h
  rw [← F.measurePreserving.integral_comp F.toMeasurableEquiv.measurableEmbedding (project y)]
  simp [project, ← eq, F.inner_map_map]

private lemma spherical (v : E) (hv : ‖v‖ = 1) (x : E) :
    ∫ u, project x u = ‖x‖ * ∫ u, project v u := by
  have h : ‖x‖ = ‖‖x‖ • v‖ := by simp [norm_smul, hv]
  rw [proj_int h, ← integral_const_mul]
  simp only [project, real_inner_smul_right, abs_mul, abs_norm, mul_left_comm]

omit [MeasurableSpace E] [BorelSpace E] in
theorem euclidean (x : ι → E) : CutCone (fun i j => dist (x i) (x j)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro a ha
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (x _) (0:E)]
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hw]
  have mass : 0 < ∫ u, project v u := by
    apply (proj_cont v).integral_pos_of_hasCompactSupport_nonneg_ne_zero (proj_compact v)
      (x := v) (fun u => mul_nonneg (le_max_left ..) (abs_nonneg _))
    norm_num [project, real_inner_self_eq_norm_sq, hv]
  apply nonneg_of_mul_nonneg_left _ mass
  simp only [Finset.sum_mul, mul_assoc, dist_eq_norm, ← spherical v hv]
  apply integrate (μ := volume) a (fun i j => project (x i - x j))
  · exact fun _ _ => (proj_cont _).integrable_of_hasCompactSupport (proj_compact _)
  intro u
  have h := mul_nonneg (le_max_left (0 : ℝ) (2 - ‖u‖)) (line (fun i => ⟪u, x i⟫) a ha)
  simp only [Finset.mul_sum, project, inner_sub_right] at h ⊢
  simpa only [mul_left_comm] using h

end Thermal.Cuts
#print axioms Thermal.Cuts.euclidean
