module

public import Continuum.CappedTrace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fractional powers as positive mixtures of capped linear functions
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
namespace Continuum.PowerCaps

def mix (q x r : ℝ) := r^(q-2) * min r x
def scale (q : ℝ) := 1 / (q*(1-q))

variable {x q : ℝ}

theorem positive (a : 0 < q) (b : q < 1) : 0 < scale q :=
  one_div_pos.mpr (mul_pos a (sub_pos.mpr b))

theorem integral (a : 0 < q) (b : q < 1) (h : 0 ≤ x) :
    (∫ r in Ioi 0, mix q x r) = scale q * x^q := by
  rcases h.eq_or_lt with e|p
  · subst x
    rw [Real.zero_rpow a.ne',mul_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r v
    rw [mix,min_eq_right (le_of_lt v),mul_zero]
  have f : EqOn (mix q x) (fun r => r^(q-1)) (Ioc 0 x) := by
    intro r k
    rw [mix,min_eq_left k.2,← Real.rpow_add_one k.1.ne',show q-2+1=q-1 by ring]
  have g : EqOn (mix q x) (fun r => r^(q-2) * x) (Ioi x) := by
    intro r k
    rw [mix,min_eq_right (le_of_lt k)]
  have left : (∫ r in Ioc 0 x, r^(q-1)) = x^q/q := by
    rw [← intervalIntegral.integral_of_le p.le,integral_rpow (Or.inl (by linarith)),
      sub_add_cancel,Real.zero_rpow a.ne',sub_zero]
  have i : IntegrableOn (mix q x) (Ioc 0 x) := by
    rw [integrableOn_congr_fun f measurableSet_Ioc]
    by_contra k
    rw [integral_undef k] at left
    exact (div_pos (Real.rpow_pos_of_pos p q) a).ne left
  have u : q-2 < -1 := by linarith
  have j := (integrableOn_congr_fun g measurableSet_Ioi (μ := volume)).mpr
    ((integrableOn_Ioi_rpow_of_lt u p).mul_const x)
  rw [← Ioc_union_Ioi_eq_Ioi p.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi i j,setIntegral_congr_fun measurableSet_Ioc f,left,
    setIntegral_congr_fun measurableSet_Ioi g,integral_mul_const,integral_Ioi_rpow_of_lt u p,
    show q-2+1=q-1 by ring,Real.rpow_sub_one p.ne',scale]
  have d : q - 1 ≠ 0 := sub_ne_zero.mpr b.ne
  have v : 1 - q ≠ 0 := sub_ne_zero.mpr b.ne'
  field_simp
  ring

theorem finite (a : 0 < q) (b : q < 1) (h : 0 ≤ x) :
    IntegrableOn (mix q x) (Ioi 0) := by
  rcases h.eq_or_lt with e|p
  · subst x
    apply (integrableOn_zero).congr_fun _ measurableSet_Ioi
    intro r v
    rw [mix,min_eq_right (le_of_lt v),mul_zero]
  by_contra k
  have u := integral a b p.le
  rw [integral_undef k] at u
  exact (mul_pos (positive a b) (Real.rpow_pos_of_pos p q)).ne u

end Continuum.PowerCaps
