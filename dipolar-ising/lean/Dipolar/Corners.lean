module

public import Dipolar.PlaneEnergy

/-!
# The local meaning of the spectral penalty

A corner contributes one precisely when its two edges join equal spins.
Count first the four corners at a site, then the four corners of a
square. Translation invariance equates the two expectations. The
second count is the square of the sum of the four spins divided by four.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Function
open Dipolar.PlaneKernel Dipolar.SpectralGap Dipolar.Stationary

namespace Dipolar.Corners

abbrev east : Site := (1,0)
abbrev north : Site := (0,1)

def turn (a b : Site) (x : Config) :=
  (1 + spin 0 x * spin a x + spin 0 x * spin b x + spin a x * spin b x) / 4
def around (x : Config) :=
  turn east north x + turn (-east) north x + turn east (-north) x + turn (-east) (-north) x
def total (x : Config) := spin 0 x + spin east x + spin north x + spin (east+north) x
def penalty (x : Config) := total x ^ 2 / 4

@[fun_prop] theorem continuous_spin (a : Site) : Continuous (spin a) :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ℝ) else -1)).comp
    (continuous_apply a)

@[fun_prop] theorem continuous_shift (a : Site) : Continuous (shift a) :=
  continuous_pi fun _ => continuous_apply _

@[fun_prop] theorem continuous_turn (a b : Site) : Continuous (turn a b) := by
  unfold turn; fun_prop

@[fun_prop] theorem continuous_around : Continuous around := by unfold around; fun_prop
@[fun_prop] theorem continuous_total : Continuous total := by unfold total; fun_prop
@[fun_prop] theorem continuous_penalty : Continuous penalty := by unfold penalty; fun_prop

theorem turn_iff (a b : Site) (x : Config) :
    turn a b x = if x 0 = x a ∧ x 0 = x b then 1 else 0 := by
  unfold turn spin
  cases x 0 <;> cases x a <;> cases x b <;> norm_num

theorem turn_nn (a b : Site) (x : Config) : 0 ≤ turn a b x := by
  rw [turn_iff]; split <;> norm_num

theorem around_nn (x : Config) : 0 ≤ around x :=
  add_nonneg (add_nonneg (add_nonneg (turn_nn _ _ _) (turn_nn _ _ _)) (turn_nn _ _ _)) (turn_nn _ _ _)

theorem overlap {x : Config}
    (h : x 0 = x east ∨ x 0 = x (-east)) (v : x 0 = x north ∨ x 0 = x (-north)) :
    1 ≤ around x := by
  unfold around
  rcases h with h|h <;> rcases v with v|v <;>
    simp only [turn_iff,h.symm,v.symm,eq_self,ite_true,true_and,and_true] <;>
    split_ifs <;> norm_num

theorem identity (x : Config) :
    penalty x = turn east north x + turn (-east) north (shift east x) +
      turn east (-north) (shift north x) + turn (-east) (-north) (shift (east+north) x) := by
  simp only [penalty,total,turn,spin_shift,zero_add,neg_add_cancel,
    neg_add_cancel_left,show -north + (east+north) = east by abel,add_comm north east]
  linarith only [spin_sq 0 x,spin_sq east x,spin_sq north x,spin_sq (east+north) x]

theorem field_point (x : Config) : |total x| ≤ 2 * penalty x := by
  unfold penalty total spin
  cases x 0 <;> cases x east <;> cases x north <;> cases x (east+north) <;> norm_num

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem integrable {f : Config → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem add {f g : Config → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add (integrable hf) (integrable hg)

theorem turn_mean (inv : Invariant μ) (a b : Site) :
    (∫ x, turn a b x ∂μ) = (1 + pair μ a + pair μ b + pair μ (b-a)) / 4 := by
  unfold turn
  rw [integral_div,add,add,add,centered inv,centered inv,centered inv] <;>
    first | fun_prop | simp

theorem around_mean (inv : Invariant μ) : (∫ x, around x ∂μ) = cost (pair μ) := by
  have e : pair μ (north-east) = pair μ (1,-1) := by
    rw [show north-east = -((1,-1):Site) by decide,Stationary.even inv]
  have f : pair μ (north - -east) = pair μ (1,1) := by
    rw [show north - -east = ((1,1):Site) by decide]
  have g : pair μ (-north - east) = pair μ (1,1) := by
    rw [show -north-east = -((1,1):Site) by decide,Stationary.even inv]
  have h : pair μ (-north - -east) = pair μ (1,-1) := by
    rw [show -north - -east = ((1,-1):Site) by decide]
  unfold around
  rw [add,add,add,turn_mean inv,turn_mean inv,turn_mean inv,turn_mean inv,
    e,f,g,h,Stationary.even inv,Stationary.even inv] <;> try fun_prop
  simp only [cost,joint,reflect,Equiv.coe_fn_mk,east,north]
  ring

theorem mean (inv : Invariant μ) : (∫ x, penalty x ∂μ) = cost (pair μ) := by
  rw [← around_mean inv]
  simp_rw [identity]
  unfold around
  rw [add,add,add,add,add,add,(inv east).integral_comp' (turn (-east) north),
    (inv north).integral_comp' (turn east (-north)),
    (inv (east+north)).integral_comp' (turn (-east) (-north))] <;> fun_prop

theorem field (inv : Invariant μ) : 2 * |magnetization μ| ≤ cost (pair μ) := by
  have e : (∫ x, total x ∂μ) = 4 * magnetization μ := by
    unfold total
    rw [add,add,add,translate inv,translate inv,translate inv,translate inv] <;> first | fun_prop | ring
  have u := (norm_integral_le_integral_norm (μ := μ) total).trans
    (integral_mono (integrable continuous_total).norm
      ((integrable continuous_penalty).const_mul 2) (fun x => by
        rw [Real.norm_eq_abs]; exact field_point x))
  rw [e,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),Real.norm_eq_abs,
    integral_const_mul,mean inv] at u
  linarith only [u]

theorem zero (inv : Invariant μ) (z : cost (pair μ) = 0) :
    ∀ᵐ x ∂μ, ∀ a : Site, total (shift a x) = 0 := by
  have h := (integral_eq_zero_iff_of_nonneg (fun x => show 0 ≤ penalty x by
    unfold penalty; positivity) (integrable continuous_penalty)).mp ((mean inv).trans z)
  refine ae_all_iff.mpr fun a => ?_
  filter_upwards [(inv a).quasiMeasurePreserving.ae h] with x hx
  change total (shift a x) ^ 2 / 4 = 0 at hx
  nlinarith

end Dipolar.Corners
