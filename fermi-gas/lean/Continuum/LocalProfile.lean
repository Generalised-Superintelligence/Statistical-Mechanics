module

public import Continuum.CosineLaw

/-!
# From a local translation estimate to a global one

Subadditivity of a volume loss turns a first order bound at the origin
into a uniform Lipschitz bound. To control the dilation difference it
then suffices to check a single neighborhood of zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum
namespace Continuum.LocalProfile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {K r : ℝ}

structure Near (μ : Measure E) (K r : ℝ) : Prop where
  nonneg : 0 ≤ K
  pos : 0 < r
  first : ∀ x, ‖x‖ ≤ r → deficit μ x ≤ K*‖x‖
  second : ∀ a, 1 ≤ a → ∀ x, ‖x‖ ≤ r →
    |a*deficit μ (a⁻¹ • x) - deficit μ x| ≤ K*‖x‖^2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem positive (μ : Measure E) (x : E) : 0 ≤ deficit μ x :=
  integral_nonneg fun _ => sub_nonneg.mpr (cos_le_one _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shrink {a : ℝ} (p : 1 ≤ a) (x : E) : ‖a⁻¹ • x‖ ≤ ‖x‖ := by
  rw [norm_smul_of_nonneg (by have := zero_lt_one.trans_le p; positivity : 0 ≤ a⁻¹)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ p)

variable (h : Near μ K r)
include h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem global_first [IsFiniteMeasure μ] :
    ∃ A, 0 ≤ A ∧ ∀ x, deficit μ x ≤ A*‖x‖ := by
  let M := 2 * μ.real Set.univ
  refine ⟨max K (M/r),h.nonneg.trans (le_max_left ..),fun x => ?_⟩
  rcases le_total ‖x‖ r with u|u
  · exact (h.first x u).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  have n : 0 ≤ M := by unfold M; positivity
  have t := h.pos
  exact ((le_abs_self _).trans (cap μ x)).trans
    ((div_mul_cancel₀ M t.ne').symm.le.trans (mul_le_mul (le_max_right ..) u t.le
      (h.nonneg.trans (le_max_left ..))))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem extend [IsFiniteMeasure μ] (sub : ∀ x y, deficit μ (x+y) ≤ deficit μ x + deficit μ y) :
    ∃ B, Profile μ B := by
  obtain ⟨A,n,lin⟩ := global_first h
  have t := h.pos
  let B := max (max K A) (A/r)
  have ka : K ≤ B := (le_max_left ..).trans (le_max_left ..)
  have aa : A ≤ B := (le_max_right ..).trans (le_max_left ..)
  refine ⟨B,n.trans aa,?_,?_⟩
  · intro x y
    have q := (lin y).trans (mul_le_mul_of_nonneg_right aa (norm_nonneg _))
    have w := (lin (-y)).trans (mul_le_mul_of_nonneg_right aa (norm_nonneg _))
    rw [norm_neg] at w
    have z := sub (x+y) (-y)
    rw [add_neg_cancel_right] at z
    exact abs_le.mpr ⟨by linarith only [z,w],by linarith only [sub x y,q]⟩
  intro a p x
  rcases le_total ‖x‖ r with u|u
  · exact (h.second a p x u).trans (mul_le_mul_of_nonneg_right ka (sq_nonneg _))
  have v := zero_lt_one.trans_le p
  have g := mul_le_mul_of_nonneg_left (lin (a⁻¹ • x)) v.le
  rw [norm_smul_of_nonneg (inv_pos.mpr v).le,show a*(A*(a⁻¹*‖x‖)) = A*‖x‖ by field_simp] at g
  have k : A*‖x‖ ≤ B*‖x‖^2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_mul_cancel₀ A t.ne').symm.le.trans
      (mul_le_mul (le_max_right ..) u t.le (n.trans aa))) (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith only [mul_nonneg v.le (positive μ (a⁻¹ • x)),lin x,k],
    by linarith only [g,positive μ x,k]⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem transfer {ν : Measure E} {c : ℝ} (p : 0 ≤ c)
    (e : ∀ x, ‖x‖ ≤ r → deficit ν x = deficit μ (c • x)) (one : c ≤ 1) :
    Near ν K r := by
  have z (x : E) : ‖c • x‖ ≤ ‖x‖ := by
    rw [norm_smul_of_nonneg p]
    exact mul_le_of_le_one_left (norm_nonneg _) one
  refine ⟨h.nonneg,h.pos,fun x t => ?_,fun a u x t => ?_⟩
  · rw [e x t]
    exact (h.first _ ((z x).trans t)).trans (mul_le_mul_of_nonneg_left (z x) h.nonneg)
  rw [e x t,e _ ((shrink u x).trans t),smul_comm c]
  exact (h.second a u _ ((z x).trans t)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (z x) _) h.nonneg)

end Continuum.LocalProfile
