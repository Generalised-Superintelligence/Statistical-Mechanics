module

public import Dipolar.FinalPressure
public import Thermal.TableLaw
public import Thermal.Crossing

/-!
# From finite comparisons to a jump in the exchange derivative

Configurations themselves index the tables. No infinite-volume
hypothesis is used. At full area cutoff an interior spin flip must
have the physical energy increment. Omitting a site from the domain
must leave legal configurations with the reference spin there.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.StripStep Dipolar.TunedStrip
open Thermal Thermal.Specification Thermal.Pure Thermal.WeakLimit Thermal.SquareSignal
open Thermal.StripeSignal Thermal.Crossing

namespace Dipolar.TunedGibbs

variable {W Λ : Type*} [Zero W] (A : Data W Λ State)

def observes (w : ℝ) (q : Λ) (P : Pair Plane) (β : ℝ) (ref : State) :=
  ∀ S : Finset Plane, ∃ D : Finset Site, ∀ i ∈ S, ∃ j ∈ D,
    TableLaw.flips (A.P (D.card+1) w q D 0) P β i ∧
    TableLaw.agrees (A.P (D.card+1) w q D 0)
      (A.P (D.card+1) w q (D.erase j) 0) ref i

variable {A} {z : ℕ → ℝ} {w β u J J₀ : ℝ} {h : ℕ} {q : Λ} {t : Bool}
variable (b : Rates A) (s : admissible A) (r : Roots A z w)

include b s r in
theorem gibbs {P : Pair Plane} {ref : State} (o : observes A w q P β ref) :
    ∃ μ : Law Plane, IsGibbs P β μ ∧ ∀ i, errorAt ref i μ ≤ η A := by
  apply TableLaw.infinite
  intro S
  obtain ⟨D,d⟩ := o S
  have a := live b s r D.card q D
  refine ⟨TableLaw.law _ a,fun i m => ?_⟩
  obtain ⟨j,k,l,f⟩ := d i m
  exact ⟨TableLaw.balance _ a l,(TableLaw.pin _ a (live b s r D.card q (D.erase j)) f).trans
    (vacancy b s r D.card q D j k)⟩

variable (hu : ((2:ℕ):ℝ) < u)

def coexist (β J : ℝ) (h : ℕ) (t : Bool) (e : ℝ) :=
  (∃ μ ν : Law Plane, IsGibbs (inversePower hu J) β μ ∧ IsGibbs (inversePower hu J) β ν ∧
    (∀ i, errorAt (stripe h t) i μ ≤ e) ∧
    (∀ i, errorAt (stripe (h+1) t) i ν ≤ e) ∧ μ ≠ ν) ∧
  β * (separation h - 16*e) ≤
    derivWithin (Periodic.pressure u β) (Set.Ioi J) J - derivWithin (Periodic.pressure u β) (Set.Iio J) J ∧
  ¬ DifferentiableAt ℝ (Periodic.pressure u β) J

include b s in
theorem kink (a : initial A) (temp : 0 < β) (pos : 0 < h) (small : 16*η A < separation h)
    (data : ∀ x, |x| ≤ 1 →
      observes A x (A.rep false) (inversePower hu (shift β J₀ h x)) β (stripe h t) ∧
      observes A x (A.rep true) (inversePower hu (shift β J₀ h x)) β (stripe (h+1) t)) :
    ∃ J, |J-J₀| ≤ 8*η A/(β * separation h) ∧ coexist hu β J h t (η A) := by
  obtain ⟨z,w,r⟩ := construct b a s
  obtain ⟨l,d⟩ := data w (r.small.trans b.small)
  obtain ⟨μ,g,p⟩ := gibbs b s r l
  obtain ⟨ν,f,v⟩ := gibbs b s r d
  let j := shift β J₀ h w
  have jump : β * (separation h - 16*η A) ≤
      derivWithin (Periodic.pressure u β) (Set.Ioi j) j -
      derivWithin (Periodic.pressure u β) (Set.Iio j) j := by
    rw [show 16*η A = 8*(η A + η A) by ring]
    exact stripe_jump pos t hu temp g f p v
  refine ⟨j,?_,⟨μ,ν,g,f,p,v,?_⟩,jump,?_⟩
  · have y := mul_pos temp (separation_bounds pos).1
    unfold j shift
    rw [add_sub_cancel_left,abs_div,abs_of_pos y]
    exact div_le_div_of_nonneg_right r.small y.le
  · rintro rfl
    obtain ⟨i,k⟩ := Function.ne_iff.mp (stripe_ne pos t)
    linarith only [error_complement k μ,p i,v i,b.small]
  · intro diff
    rw [diff.derivWithin (uniqueDiffWithinAt_Ioi j),
        diff.derivWithin (uniqueDiffWithinAt_Iio j),sub_self] at jump
    exact (mul_pos temp (sub_pos.mpr small)).not_ge jump

end Dipolar.TunedGibbs
