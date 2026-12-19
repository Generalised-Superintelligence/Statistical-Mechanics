module

public import Dipolar.NodeWindow

/-!
# Rational rectangles containing the two contact frequencies

The two-sided fourth-order estimate suffices even at width ten.
Strict upper bounds permit a projective parametrization without
taking a limit on the right side of either interval.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.NodeComparison
open Dipolar.SecondPolynomial (X)

namespace Dipolar.NodeLocation

theorem growth {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (l : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (p : 0 ≤ x) : f 0 ≤ f x :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).hasDerivWithinAt) (fun x h => l x (interior_subset h))
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr p) p

theorem sine {x : ℝ} (p : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  have d (t : ℝ) := ((hasDerivAt_sin t).sub (hasDerivAt_id' t)).add
    (((hasDerivAt_id' t).fun_pow 3).div_const 6)
  have e := growth d (fun t _ => by
    norm_num
    linarith only [one_sub_sq_div_two_le_cos (x:=t)]) p
  simp only [Pi.add_apply,Pi.sub_apply,sin_zero] at e
  linarith only [e]

theorem cosine {x : ℝ} (p : 0 ≤ x) : x^2/2 - x^4/24 ≤ X x := by
  have d (t : ℝ) := (((hasDerivAt_cos t).neg).sub
    (((hasDerivAt_id' t).fun_pow 2).div_const 2)).add
    (((hasDerivAt_id' t).fun_pow 4).div_const 24)
  have e := growth d (fun t ht => by
    norm_num
    linarith only [sine ht]) p
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,cos_zero] at e
  unfold X
  linarith only [e]

def length (h : ℕ) := (h+1)^2

theorem original {x d : ℝ} (p : 0 ≤ x) (q : 11 ≤ d) :
    x^2/2 - x^4/(24*121) ≤ d^2 * X (x/d) ∧ d^2 * X (x/d) ≤ x^2/2 := by
  have t : 0 < d := by linarith
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (cosine (div_nonneg p t.le)) (sq_nonneg _))
    rw [show d^2*((x/d)^2/2-(x/d)^4/24) = x^2/2 - x^4/(24*d^2) by field_simp]
    have : (121:ℝ) ≤ d^2 := by nlinarith
    gcongr
  · apply le_trans (mul_le_mul_of_nonneg_left
      (show X (x/d) ≤ (x/d)^2/2 by unfold X;linarith only [one_sub_sq_div_two_le_cos (x:=x/d)])
      (sq_nonneg d))
    exact le_of_eq (by field_simp)

theorem locate {h : ℕ} (w : 10 ≤ h) :
    48 < 10*(length h:ℝ)*X (first h) ∧ (length h:ℝ)*X (first h) < 5 ∧
    41 < (length h:ℝ)*X (third h) ∧ (length h:ℝ)*X (third h) < 45 := by
  have t : (11:ℝ) ≤ h+1 := by linarith only [show (10:ℝ) ≤ h by exact_mod_cast w]
  obtain ⟨i,j⟩ := original pi_pos.le t
  obtain ⟨k,l⟩ := original (show 0 ≤ 3*π by positivity) t
  have p : (3.14:ℝ)^2 < π^2 := by gcongr;exact pi_gt_d2
  have q : π^2 < (3.15:ℝ)^2 := by gcongr;exact pi_lt_d2
  have r : π^4 < (3.15:ℝ)^4 := by gcongr;exact pi_lt_d2
  unfold length first third
  push_cast
  constructor
  · linarith only [i,p,r]
  exact ⟨by linarith only [j,q],by linarith only [k,p,r],by linarith only [l,q]⟩

end Dipolar.NodeLocation
