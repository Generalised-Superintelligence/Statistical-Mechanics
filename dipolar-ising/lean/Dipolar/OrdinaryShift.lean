module

public import Dipolar.SecondActivity

/-!
# The first ordinary coexistence curve

The two first activities cancel. One extra diagonal per site
survives in the width-one phase. The separation of the slopes
is one, so this is also the coefficient of the exchange shift.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.Coexistence Dipolar.GibbsEnergy Dipolar.SpinCutoff
open Thermal Thermal.SquareSignal Thermal.StripeSignal Thermal.Pure
open Dipolar.OrdinaryDensity Dipolar.OrdinaryTie
open Dipolar.OrdinarySpectrum (diagonal)
open Dipolar.LimitEnergy (spinCost)
open scoped Classical
namespace Dipolar.OrdinaryShift

def location (J : ℝ → ℝ) :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    |exp (β*diagonal) * (β*(J β⁻¹ - exchange false 1)) - 1| ≤ C * exp (-(β*r))

variable {a B : ℝ} {J : ℝ → ℝ} {f : Pattern 1 false → TwinSlopes.Laws}

theorem narrow (c : Choice 1 false) :
    EnergyList.Data c (rep c.pos false false) spinCost (12/5) (activity 1) :=
  LocalSpectrum.data (q := rep c.pos false false) (listed (.inl rfl)) c

theorem wide (c : Choice 1 false) :
    EnergyList.Data c (rep c.pos false true) spinCost (12/5) (activity 2) :=
  LocalSpectrum.data (q := rep c.pos false true) (listed (.inr rfl)) c

theorem expand (v : Coexistence.Curve 1 false a B J f) : location J := by
  have p : 0 < (1:ℕ) := by decide
  obtain ⟨l,i,j,k⟩ := OrdinarySpectrum.order
  obtain ⟨r,C,u,s,t⟩ := SecondActivity.coefficient v (LabelSlope.right p false false)
    (LabelSlope.right p false true) p l i.le (by linarith only [j] : diagonal < 12/5)
    k narrow wide
  refine ⟨r,C,u,s,?_⟩
  filter_upwards [t] with β e
  have y : Crossing.separation 1 = 1 := by norm_num [Crossing.separation]
  rw [cancellation,y,mul_one,mul_sub,← exp_add,add_neg_cancel,exp_zero] at e
  exact e

theorem above (q : location J) : ∀ᶠ β : ℝ in atTop, exchange false 1 < J β⁻¹ := by
  obtain ⟨r,C,u,_,v⟩ := q
  have l := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (StripCooling.linear u))).const_mul C
  rw [mul_zero] at l
  filter_upwards [v,eventually_gt_atTop (0:ℝ),l.eventually (gt_mem_nhds zero_lt_one)] with β e k j
  change C * exp (-(β*r)) < 1 at j
  by_contra! b
  have z := mul_nonpos_of_nonneg_of_nonpos (exp_pos (β*diagonal)).le
    (mul_nonpos_of_nonneg_of_nonpos k.le (sub_nonpos.mpr b))
  linarith only [z,j,(abs_le.mp e).1]

theorem transition :
    ∃ a B J f, Coexistence.Curve 1 false a B J f ∧ location J ∧
      ∀ᶠ β : ℝ in atTop, exchange false 1 < J β⁻¹ := by
  obtain ⟨a,B,J,f,p⟩ := Coexistence.transition (by decide : 0 < 1) false
  have q := expand p
  exact ⟨a,B,J,f,p,q,above q⟩

theorem selected : FixedExchange.selected 1 false 1 := by
  obtain ⟨_,_,_,_,p,_,v⟩ := transition
  exact FixedExchange.narrow (by decide : 0 < 1) p v

end Dipolar.OrdinaryShift
