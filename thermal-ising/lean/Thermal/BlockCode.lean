module

public import Thermal.JoinedCode

/-!
# Two ways to bound the information in a region

An encoding can reveal extra information. Only recovery of the
observations in the requested region is necessary. The second bound
is the submodularity of Shannon entropy for the observed variables.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Observation
open scoped Classical
namespace Thermal.BlockCode

variable {Ω I α Γ : Type*} [Fintype Ω] [DecidableEq α]
variable (X : I → Ω → α) {p : Ω → ℝ} (pos : ∀ x, 0 < p x) (norm : ∑ x, p x = 1)

include pos norm in
theorem budget (r : Ω → ℝ) (u : ∀ x, 0 < r x) (v : ∑ x, p x * r x ≤ 1) :
    ∑ x, p x * log (r x) ≤ 0 := by
  have h := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (u x)) (pos x).le
  simp only [mul_sub,mul_one,sum_sub_distrib,norm] at h
  exact h.trans (sub_nonpos.mpr v)

variable (A : Finset I) (code : Ω → Γ)
variable (decode : ∀ x y, code x = code y → x ∈ cell X A y)

include pos decode in
theorem multiple (g : Γ) :
    ∑ x ∈ univ.filter (fun x => code x = g), p x / mass X p A x ≤ 1 := by
  let F := univ.filter (fun x => code x = g)
  by_cases h : F.Nonempty
  · obtain ⟨y,hy⟩ := h
    have hs : F ⊆ cell X A y := fun x hx =>
      decode x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rw [← restricted X pos A y]
    exact sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
      div_nonneg (pos x).le (positive X pos _ _).le
  · rw [show univ.filter (fun x => code x = g) = ∅ from not_nonempty_iff_eq_empty.mp h,
      sum_empty]
    exact zero_le_one

include pos norm decode in
theorem encode [Fintype Γ] (w : Γ → ℝ) (v : ∀ g, 0 ≤ w g)
    (z : ∑ g, w g ≤ 1) (live : ∀ x, 0 < w (code x)) :
    info X p A ≤ ∑ x, p x * (-log (w (code x))) := by
  let r := fun x => w (code x) / mass X p A x
  have f : ∑ x, p x * r x ≤ 1 := by
    rw [← sum_fiberwise univ code]
    apply le_trans _ z
    apply sum_le_sum
    intro g _
    have e := mul_le_mul_of_nonneg_left (multiple X pos A code decode g) (v g)
    rw [mul_one,mul_sum] at e
    apply le_trans _ e
    apply le_of_eq
    apply sum_congr rfl
    intro x hx
    unfold r
    rw [(mem_filter.mp hx).2]
    ring
  have h := budget pos norm r (fun x => div_pos (live x) (positive X pos A x)) f
  have b (x) : log (r x) = log (w (code x)) - log (mass X p A x) :=
    log_div (live x).ne' (positive X pos A x).ne'
  simp only [b,mul_sub,sum_sub_distrib] at h
  simp only [info,mul_neg,sum_neg_distrib]
  linarith only [h]

include pos norm in
theorem submodular [DecidableEq I] (B : Finset I) :
    info X p (A ∪ B) + info X p (A ∩ B) ≤ info X p A + info X p B := by
  let r := fun x => mass X p A x * mass X p B x /
    (mass X p (A ∩ B) x * mass X p (A ∪ B) x)
  have m := positive X pos
  have h := budget pos norm r (fun x => div_pos (mul_pos (m _ _) (m _ _))
    (mul_pos (m _ _) (m _ _))) (JoinedCode.normalized X pos A B norm)
  have g (x) : log (r x) = log (mass X p A x) + log (mass X p B x) -
      (log (mass X p (A ∩ B) x) + log (mass X p (A ∪ B) x)) := by
    unfold r
    rw [log_div (mul_pos (m _ _) (m _ _)).ne' (mul_pos (m _ _) (m _ _)).ne',
      log_mul (m _ _).ne' (m _ _).ne', log_mul (m _ _).ne' (m _ _).ne']
  simp only [g,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at h
  simp only [info,mul_neg,sum_neg_distrib]
  linarith only [h]

end Thermal.BlockCode
