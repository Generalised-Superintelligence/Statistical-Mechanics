module

public import Dipolar.ThermalArc

/-!
# A continuously differentiable coexistence curve at every inverse-cube tie

The temperature interval depends on the width and on which row of
the stripe table it belongs to. Within each interval the same exchange
works for the entire family. Uniqueness concerns exchanges carrying
the stated phases at the stated accuracy.
-/

@[expose] public section
noncomputable section
open Set Filter Real Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.ThermalInput Dipolar.ThermalArc Dipolar.SpinCorner Dipolar.PureCrossing
open Thermal Thermal.Crossing Thermal.TwinSlopes
open scoped Classical
namespace Dipolar.SmoothCrossing

variable {h : ℕ} {t : Bool} {a B β : ℝ} {w : ℝ → ℝ} {c : Choice h t}

theorem at_point (p : Track c w a B) (v : β ∈ Ioi B) :
    let J := coupling h t w β
    let e := exp (-(a*β))
    |J - exchange t h| ≤ 8*e/(β*separation h) ∧
      family h t β J e ∧
      0 < β*(separation h-16*e) ∧
      β*(separation h-16*e) ≤ jump β J ∧
      ¬ DifferentiableAt ℝ (Periodic.pressure 3 β) J ∧
      ∀ K, family h t β K e → K = J := by
  obtain ⟨b,m,z,r⟩ := p.tuned β v
  have e := p.bound β v
  have s := enlarge (PureCrossing.ordered b m r) e
  have d : 16*exp (-(a*β)) < separation h := by
    have r : 32 * exp (-(a*β)) ≤ separation h := p.small β v
    linarith only [r,exp_pos (-(a*β))]
  have k := corner c.pos b (PureCrossing.reference s) d
  refine ⟨?_,s,mul_pos b (sub_pos.mpr d),k.1,k.2,fun _ q => PureCrossing.unique c.pos b d q s⟩
  have y := mul_pos b (separation_bounds c.pos).1
  dsimp only [coupling,ExpandingSquares.current]
  rw [shift,add_sub_cancel_left,abs_div,abs_of_pos y]
  exact div_le_div_of_nonneg_right (r.small.trans
    (mul_le_mul_of_nonneg_left e (by norm_num))) y.le

/-- Every ordinary and staggered tie of the two-dimensional inverse-cube
model extends to a C¹ curve of pure stripe phases with a pressure corner. -/
theorem crossings (p : 0 < h) (t : Bool) :
    ∃ (a T₀ : ℝ) (J : ℝ → ℝ), 0 < a ∧ 0 < T₀ ∧ J 0 = exchange t h ∧
      ContDiffOn ℝ 1 J (Ico 0 T₀) ∧ HasDerivWithinAt J 0 (Ico 0 T₀) 0 ∧
      ∀ T ∈ Ioo 0 T₀,
        |J T - exchange t h| ≤ 8*T*exp (-(a/T))/separation h ∧
        family h t T⁻¹ (J T) (exp (-(a/T))) ∧
        0 < T⁻¹*(separation h-16*exp (-(a/T))) ∧
        T⁻¹*(separation h-16*exp (-(a/T))) ≤ jump T⁻¹ (J T) ∧
        ¬ DifferentiableAt ℝ (Periodic.pressure 3 T⁻¹) (J T) ∧
        ∀ K, family h t T⁻¹ K (exp (-(a/T))) → K = J T := by
  obtain ⟨c⟩ := exists_choice p t
  obtain ⟨w,a,B,y⟩ := track c
  obtain ⟨μ,ν,k,f,g⟩ := arc y
  let J := coupling h t w
  let J₀ := exchange t h
  refine ⟨a,B⁻¹,Cooling.curve J₀ 1 (TwinSlopes.center J₀ J),y.decay,inv_pos.mpr y.positive,
    by simp [Cooling.curve,J₀],TangentCurve.regular k f g,TangentCurve.flat k,?_⟩
  intro T u
  have s := at_point y (show T⁻¹ ∈ Ioi B from (lt_inv_comm₀ u.1 y.positive).mp u.2)
  rw [TangentCurve.positive J₀ J u.1,div_eq_mul_inv a T]
  refine ⟨s.1.trans (le_of_eq ?_),s.2⟩
  rw [← div_div,div_inv_eq_mul]
  ring

end Dipolar.SmoothCrossing
