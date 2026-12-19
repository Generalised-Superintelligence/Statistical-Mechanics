module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Polynomial approximation with a prescribed power gain at zero
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Continuum.WeightedPolynomial

variable {u q C δ ε : ℝ} {f : ℝ → ℝ}

theorem power (p : 0 < q) (h : q ≤ u) {x : ℝ} (k : x ∈ Icc (0:ℝ) 1) : x^u ≤ x^q :=
  Real.rpow_le_rpow_of_exponent_ge_of_imp k.1 k.2 h (fun _ t => ((p.trans_le h).ne' t).elim)

theorem small (d : q < u) (e : 0 < ε) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ C*δ^(u-q) ≤ ε := by
  have t := ((Real.continuousAt_rpow_const 0 (u-q) (Or.inr (sub_nonneg.mpr d.le))).tendsto
    |>.const_mul C).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [Real.zero_rpow (sub_pos.mpr d).ne',mul_zero] at t
  obtain ⟨δ,p,j⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (t.eventually (gt_mem_nhds e))).exists
  exact ⟨δ,p,le_of_lt j⟩

def truncate (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x / max x δ

theorem error (v : 0 < q) (p : 0 < δ) (d : q < u) (c : 0 ≤ C) (e : 0 < ε) (m : C*δ^(u-q) ≤ ε)
    (b : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C*x^u) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    |f x - x * truncate δ f x| ≤ ε*x^q := by
  have k := h.1
  rw [truncate]
  rcases le_total δ x with a|a
  · rw [max_eq_left a,mul_div_cancel₀ _ (p.trans_le a).ne',sub_self,abs_zero]
    exact mul_nonneg e.le (Real.rpow_nonneg k _)
  rw [max_eq_right a,show f x - x*(f x/δ) = f x * (1-x/δ) by ring,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one p).mpr a))]
  calc
    _ ≤ |f x| := mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (div_nonneg k p.le))
    _ ≤ C * x^u := b x h
    _ = C * x^(u-q) * x^q := by rw [mul_assoc,← Real.rpow_add_of_nonneg k (sub_nonneg.mpr d.le) v.le,sub_add_cancel]
    _ ≤ ε*x^q := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow k a (sub_nonneg.mpr d.le)) c).trans m)
      (Real.rpow_nonneg k _)

theorem approximate (p : q ∈ Ioo (0:ℝ) 1) (d : q < u) (c : 0 ≤ C)
    (h : ContinuousOn f (Icc 0 1)) (b : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C*x^u) (e : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ x ∈ Icc (0:ℝ) 1, |f x - x*P.eval x| ≤ ε*x^q := by
  obtain ⟨δ,k,m⟩ := small d (half_pos e) C
  have j : ContinuousOn (truncate δ f) (Icc 0 1) :=
    h.div (continuous_id.max continuous_const).continuousOn fun x _ => (k.trans_le (le_max_right x δ)).ne'
  obtain ⟨P,t⟩ := exists_polynomial_near_of_continuousOn 0 1 _ j _ (half_pos e)
  refine ⟨P,fun x v => ?_⟩
  have r : x ≤ x^q := by simpa using power p.1 p.2.le v
  refine (abs_sub_le _ (x * truncate δ f x) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg v.1,abs_sub_comm (truncate δ f x)]
  refine (add_le_add (error p.1 k d c (half_pos e) m b v)
    (mul_le_mul r (t x v).le (abs_nonneg _) (Real.rpow_nonneg v.1 q))).trans_eq ?_
  ring

end Continuum.WeightedPolynomial
