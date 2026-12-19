module

public import Continuum.FermiLog
public import Continuum.Renyi

/-!
# All positive Rényi orders as analytic tests in log odds
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
open Continuum.FermiLog (soft fill)
open Continuum.LogisticContour (Test)
open Continuum.LogisticTransform
namespace Continuum.RenyiStrip

def H (α : ℝ) (z : ℂ) :=
  if α = 1 then soft z - z * fill z
  else (soft (α*z) - α * soft z) / (1-(α:ℂ))

variable {α : ℝ} {z : ℂ}

theorem analytic (a : |z.im| < Real.pi/2) (b : |((α:ℂ)*z).im| < Real.pi/2) :
    AnalyticAt ℂ (H α) z := by
  by_cases k : α = 1
  · simp only [k,show H 1 = fun z => soft z - z * fill z by funext x; simp [H]]
    exact (FermiLog.analytic a).sub (analyticAt_id.mul (FermiLog.analytic_fill a))
  have c : 1-(α:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm k)
  have f : AnalyticAt ℂ (fun u => (α:ℂ)*u) z := analyticAt_const.mul analyticAt_id
  rw [show H α = fun u => (soft (α*u)-α*soft u)/(1-(α:ℂ)) by funext u; simp [H,k]]
  exact (((FermiLog.analytic b).comp f).sub
    (analyticAt_const.mul (FermiLog.analytic a))).div analyticAt_const c

theorem reflect (a : |z.im| < Real.pi/2) (b : |((α:ℂ)*z).im| < Real.pi/2) :
    H α (-z) = H α z := by
  unfold H
  split
  · rw [FermiLog.reflect a,FermiLog.complement a]
    ring
  rw [mul_neg,FermiLog.reflect b,FermiLog.reflect a]
  ring

theorem one (a : |z.im| < Real.pi/2) :
    ‖H 1 z‖ ≤ (4+2*Real.pi)*ray (1/2) z.re := by
  rcases le_total z.re 0 with k|k
  · rw [H,ite_eq_left rfl,ray,abs_of_nonpos k,show -(1/2*(-z.re))=z.re/2 by ring]
    exact FermiLog.tail a k
  rw [← reflect a (by simpa),H,ite_eq_left rfl,ray,abs_of_nonneg k]
  have e := FermiLog.tail (z := -z) (by simpa) (by simpa)
  rw [Complex.neg_re,show -z.re/2 = -(1/2*z.re) by ring] at e
  exact e

def price (α : ℝ) := ((2+Real.pi)+α*(2+Real.pi))/|1-α|

theorem tail (u : 0 < α) (n : α ≠ 1) (a : |z.im| < Real.pi/2)
    (b : |((α:ℂ)*z).im| < Real.pi/2) (k : z.re ≤ 0) :
    ‖H α z‖ ≤ price α * Real.exp (min α 1*z.re) := by
  rw [H,ite_eq_right n,norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,price,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((norm_sub_le ..).trans ?_) (abs_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.le,add_mul,mul_assoc]
  have p := FermiLog.bound b
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at p
  have l : 0 ≤ 2+Real.pi := by positivity
  refine add_le_add (p.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left ..) k)) l)) ?_
  apply mul_le_mul_of_nonneg_left _ u.le
  refine (FermiLog.bound a).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) l)
  simpa using mul_le_mul_of_nonpos_right (min_le_right α 1) k

theorem other (u : 0 < α) (n : α ≠ 1) (a : |z.im| < Real.pi/2)
    (b : |((α:ℂ)*z).im| < Real.pi/2) :
    ‖H α z‖ ≤ price α * ray (min α 1) z.re := by
  rcases le_total z.re 0 with k|k
  · rw [ray,abs_of_nonpos k,mul_neg,neg_neg]
    exact tail u n a b k
  rw [← reflect a b,ray,abs_of_nonneg k]
  have e := tail u n (z := -z) (by simpa) (by rwa [mul_neg,Complex.neg_im,abs_neg]) (by simpa)
  rwa [Complex.neg_re,mul_neg] at e

theorem test (u : 0 < α) : ∃ δ b C, Test (H α) δ b C := by
  obtain ⟨δ,p,l⟩ := exists_between (lt_min (by positivity : 0 < Real.pi/2)
    (div_pos (by positivity : 0 < Real.pi/2) u))
  have v := lt_of_lt_of_le l (min_le_left ..)
  have g := (lt_div_iff₀ u).mp (lt_of_lt_of_le l (min_le_right ..))
  have a (z : ℂ) (k : |z.im| ≤ δ) := k.trans_lt v
  have b (z : ℂ) (k : |z.im| ≤ δ) : |((α:ℂ)*z).im| < Real.pi/2 := by
    rw [Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,
      abs_mul,abs_of_pos u,mul_comm]
    exact (mul_le_mul_of_nonneg_right k u.le).trans_lt g
  have r : δ < Real.pi := by linarith
  have d := fun z k => analytic (a z k) (b z k)
  by_cases m : α = 1
  · refine ⟨δ,1/2,4+2*Real.pi,p,r,by norm_num,by positivity,d,?_⟩
    intro z k
    rw [m]
    exact one (a z k)
  exact ⟨δ,min α 1,price α,p,r,lt_min u zero_lt_one,by unfold price; positivity,d,
    fun z k => other u m (a z k) (b z k)⟩

end Continuum.RenyiStrip
