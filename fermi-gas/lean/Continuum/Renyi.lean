module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar entropy tests

We need an upper bound by a positive power at the empty end of the
spectrum. A square root suffices for the von Neumann test. For Rényi
orders below one the exponent must be allowed to depend on the order.
-/

@[expose] public section
noncomputable section
open Set Real
namespace Continuum.Renyi

def entropy (α x : ℝ) :=
  if α = 1 then -(x*log x) - (1-x)*log (1-x)
  else log (x^α + (1-x)^α) / (1-α)

def Admissible (f : ℝ → ℝ) :=
  ∃ q C : ℝ, 0 < q ∧ 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ C*x^q

variable {α x : ℝ}

theorem reflect (α x : ℝ) : entropy α (1-x) = entropy α x := by
  simp only [entropy,sub_sub_cancel]
  split
  · ring
  · rw [add_comm]

theorem loss (u : 0 ≤ x) : -(x*log x) ≤ 1-x := by
  rcases u.eq_or_lt with e|p
  · simp [← e]
  have v := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos p) p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne'] at v
  linarith

theorem small (u : 0 ≤ x) : -(x*log x) ≤ 2*√x := by
  have v := mul_le_mul_of_nonneg_left (loss (sqrt_nonneg x)) (sqrt_nonneg x)
  rw [log_sqrt u,mul_neg,← mul_assoc,Real.mul_self_sqrt u,mul_sub,Real.mul_self_sqrt u] at v
  linarith

theorem one : Admissible (entropy 1) := by
  refine ⟨1/2,3,by norm_num,by norm_num,fun x h => ?_⟩
  have p := sub_nonneg.mpr h.2
  have r : 1-x ≤ 1 := sub_le_self _ h.1
  rw [entropy,ite_eq_left rfl,← Real.sqrt_eq_rpow]
  refine ⟨sub_nonneg.mpr ?_,?_⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos p (log_nonpos p r)).trans
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h.1 (log_nonpos h.1 h.2)))
  have v : x ≤ √x := by
    rw [sqrt_eq_rpow]
    exact self_le_rpow_of_le_one h.1 h.2 (by norm_num)
  linarith only [small h.1,loss p,v]

theorem low (p : 0 < α) (a : α < 1) : Admissible (entropy α) := by
  have z := sub_pos.mpr a
  refine ⟨α,(1-α)⁻¹,p,by positivity,fun x h => ?_⟩
  have t := sub_nonneg.mpr h.2
  have s := sub_le_self (1:ℝ) h.1
  have u : 1 ≤ x^α+(1-x)^α := by
    linarith only [self_le_rpow_of_le_one h.1 h.2 a.le,self_le_rpow_of_le_one t s a.le]
  rw [entropy,ite_eq_right a.ne,← div_eq_inv_mul]
  exact ⟨div_nonneg (log_nonneg u) z.le,div_le_div_of_nonneg_right
    ((log_le_sub_one_of_pos (zero_lt_one.trans_le u)).trans
      (by linarith only [rpow_le_one t s p.le])) z.le⟩

theorem power_le (a : 1 < α) (h : x ∈ Icc (0:ℝ) 1) : x^α ≤ x := by
  rcases h.1.eq_or_lt with e|u
  · rw [← e,Real.zero_rpow (zero_lt_one.trans a).ne']
  exact (rpow_le_rpow_of_exponent_ge u h.2 a.le).trans_eq (rpow_one _)

theorem high (a : 1 < α) : Admissible (entropy α) := by
  have v := zero_lt_one.trans a
  have p := sub_pos.mpr a
  refine ⟨1,2*α/(α-1),by norm_num,by positivity,fun x h => ?_⟩
  let y := max x (1-x)
  have t := sub_nonneg.mpr h.2
  have u : 1/2 ≤ y := by
    unfold y
    apply le_max_iff.mpr
    rcases le_total x (1/2) with e|e
    · right
      linarith
    exact Or.inl e
  have q : 0 < y := lt_of_lt_of_le (by norm_num) u
  have j : y^α ≤ x^α + (1-x)^α := by
    unfold y
    rcases le_total x (1-x) with e|e
    · rw [max_eq_right e]
      exact le_add_of_nonneg_left (rpow_nonneg h.1 _)
    rw [max_eq_left e]
    exact le_add_of_nonneg_right (rpow_nonneg t _)
  have w : x^α + (1-x)^α ≤ 1 := by
    linarith only [power_le a h,power_le a (show 1-x ∈ Icc (0:ℝ) 1 from ⟨t,sub_le_self _ h.1⟩)]
  rw [entropy,ite_eq_right a.ne',Real.rpow_one,show 1-α = -(α-1) by ring,div_neg,← neg_div,div_mul_eq_mul_div]
  refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos ((rpow_pos_of_pos q α).le.trans j) w)) p.le,
    div_le_div_of_nonneg_right ?_ p.le⟩
  have l := log_le_log (rpow_pos_of_pos q α) j
  rw [log_rpow q] at l
  have r : -(log y) ≤ 2*x := by
    apply le_of_mul_le_mul_left _ q
    have z : 1-x ≤ y := le_max_right _ _
    nlinarith only [loss q.le,z,mul_le_mul_of_nonneg_right u h.1]
  linarith only [l,mul_le_mul_of_nonneg_left r v.le]

theorem admissible (p : 0 < α) : Admissible (entropy α) := by
  rcases lt_trichotomy α 1 with a|a|a
  · exact low p a
  · rw [a]; exact one
  exact high a

end Continuum.Renyi
