module

public import Continuum.SpectralBody

/-!
# Fourier profiles of bounded open convex bodies

An interior ball suffices for both bounds. In particular, flat faces
and corners cause no change in the power of the error term.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Set Continuum.Dilation Continuum.FirstVariation Continuum.BodyRays
open Continuum.SpectralBody Continuum.Cosine Continuum.ScaleSpectrum
namespace Continuum.ConvexSpectrum

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} {c : E} {b : ℝ}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem subadditive (fin : μ S < ⊤) (x y : E) :
    loss μ S (x+y) ≤ loss μ S x + loss μ S y := by
  let B := (fun z => x+z) ⁻¹' leave S y
  have sub : leave S (x+y) ⊆ leave S x ∪ B := by
    rintro z ⟨k,l⟩
    by_cases p : x+z ∈ S
    · exact Or.inr ⟨p,fun a => l (by
        change x+y+z ∈ S
        rw [add_comm x y,add_assoc]
        exact a)⟩
    exact Or.inl ⟨k,p⟩
  have m (v : E) : μ (leave S v) < ⊤ := (measure_mono sdiff_subset).trans_lt fin
  have w : μ B = μ (leave S y) := measure_preimage_add μ x _
  have e : μ.real B = μ.real (leave S y) := congrArg ENNReal.toReal w
  exact ((measureReal_mono sub (measure_union_lt_top (m x) (w.trans_lt (m y))).ne).trans
    (measureReal_union_le ..)).trans_eq (by rw [e]; rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit (x : E) (u : x ≠ 0) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr u)]

variable (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
  (hc : c ∈ S) (p : 0 < b) (ball : Metric.closedBall c b ⊆ S)
include cv op fin hc p ball

theorem linear (x : E) : loss μ S x ≤ rate E b * μ.real S * ‖x‖ := by
  by_cases a : x = 0
  · simp [a,loss,leave]
  have z := norm_pos_iff.mpr a
  have h := upper_estimate cv op fin hc (inside_ball p ball (unit x a)) p z
  have l := h.1.trans (mul_le_mul_of_nonneg_left h.2.2 z.le)
  rwa [smul_inv_smul₀ z.ne',mul_comm ‖x‖] at l

theorem shifted (x y : E) : |loss μ S (x+y)-loss μ S x| ≤ rate E b * μ.real S * ‖y‖ := by
  have d := subadditive fin (x+y) (-y)
  rw [add_neg_cancel_right] at d
  have a := linear cv op fin hc p ball (-y)
  rw [norm_neg] at a
  apply abs_le.mpr
  exact ⟨by linarith only [d,a],by linarith only [subadditive fin x y,linear cv op fin hc p ball y]⟩

theorem cancel {a : ℝ} (v : 1 ≤ a) (x : E) :
    |a*loss μ S (a⁻¹ • x)-loss μ S x| ≤ (2*remainder μ S b)*‖x‖^2 := by
  by_cases z : x = 0
  · simp [z,loss,leave]
  have k := norm_pos_iff.mpr z
  have r := zero_lt_one.trans_le v
  let u := ‖x‖⁻¹ • x
  have h : c+b • u ∈ S := inside_ball p ball (unit x z)
  have q := quadratic cv op fin hc h p k
  have m := quadratic cv op fin hc h p (div_pos k r)
  have e : ‖x‖ • u = x := smul_inv_smul₀ k.ne' _
  rw [e] at q
  rw [div_eq_inv_mul,mul_smul,e] at m
  have n : 0 ≤ remainder μ S b := by
    have a : 0 ≤ μ.real S := measureReal_nonneg
    unfold remainder rate
    positivity
  have t := mul_le_mul_of_nonneg_left m r.le
  rw [← abs_of_pos r,← abs_mul,abs_of_pos r,mul_sub,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ r.ne',one_mul] at t
  have l : a*(remainder μ S b*(a⁻¹*‖x‖)^2) ≤ remainder μ S b*‖x‖^2 := by
    rw [show a*(remainder μ S b*(a⁻¹*‖x‖)^2) = remainder μ S b*‖x‖^2/a by field_simp]
    exact div_le_self (by positivity) v
  have w := abs_sub_le (a * loss μ S (a⁻¹ • x)) (‖x‖*variation μ S u) (loss μ S x)
  rw [abs_sub_comm (‖x‖*variation μ S u)] at w
  exact (w.trans (add_le_add (t.trans l) q)).trans_eq (by ring)

end Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {S : Set E}

theorem profile (cv : Convex ℝ S) (op : IsOpen S) (fin : volume S < ⊤) (ne : S.Nonempty) :
    ∃ K, Profile (angular S) K := by
  obtain ⟨c,hc⟩ := ne
  obtain ⟨b,p,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hc)
  let A := rate E b * volume.real S
  let B := 2*remainder volume S b
  have n : 0 ≤ volume.real S := measureReal_nonneg
  have z : 0 ≤ A := by unfold A rate; positivity
  refine ⟨max A B,z.trans (le_max_left ..),?_,?_⟩
  · intro x y
    rw [deficit_eq op.measurableSet fin,deficit_eq op.measurableSet fin]
    exact (shifted cv op fin hc p h x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  intro a u x
  rw [deficit_eq op.measurableSet fin,deficit_eq op.measurableSet fin]
  exact (cancel cv op fin hc p h u x).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))

end Continuum.ConvexSpectrum
