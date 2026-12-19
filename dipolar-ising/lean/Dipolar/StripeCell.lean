module

public import Dipolar.StripePeriod

/-!
# Energy of a periodic stripe and equality in the periodic bound
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.PlaneKernel Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.StripeGeometry Dipolar.StripeLaw Dipolar.StripeEnergy
open Dipolar.TorusHamiltonian Dipolar.StripePeriod Dipolar.StripeMinimum
open Dipolar.Board (Phase)
open Dipolar.CheckerBound (regular)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.StripeCell

variable {J : ℝ} {n k h : ℕ} {x : Config}

theorem local_sum (J : ℝ) (p : 0 < k) (v : Bool) (y : Phase k) :
    let w := sample p v y
    flat w ∧ regular false w ∧ regular true w ∧
    localValue J false w + localValue J true w = value J k := by
  have u := patterned p v y
  have r := orbit p v y
  have a : regular v (sample p v y) := Or.inr ⟨k,p,y,trivial,r⟩
  have b : localValue J v (sample p v y) = value J k := by
    rw [localValue,LineGain.length,OrbitWidth.periodic r]
  obtain ⟨s,e⟩ := complementary u J
  refine ⟨flat_of_profile u,?_⟩
  cases v
  · exact ⟨a,s,by simp only [Bool.not_false] at e;rw [b,e,add_zero]⟩
  · exact ⟨s,a,by simp only [Bool.not_true] at e;rw [b,e,zero_add]⟩

theorem evaluation (J : ℝ) (p : 0 < k) (v : Bool) (y : Phase k)
    (r : tile n x = sample p v y) :
    energy (law n x) J 0 = reference J k := by
  have o : ∀ᵐ z ∂law n x, flat z ∧ regular false z ∧ regular true z ∧
      localValue J false z + localValue J true z = value J k := by
    rw [PeriodicEnergy.support]
    intro i _
    rw [r,StripeGeometry.translate]
    exact local_sum J p v _
  have f := invariant n x
  have m := (line f J false).2.mpr (o.mono fun _ a => a.2.1)
  have l := (line f J true).2.mpr (o.mono fun _ a => a.2.2.1)
  have g : (∫ z, localValue J false z + localValue J true z ∂law n x) =
      ∫ _ : Config, value J k ∂law n x :=
    integral_congr_ae (o.mono fun _ a => a.2.2.2)
  rw [integral_add (cost_int _ _ _) (cost_int _ _ _),m,l,integral_const,probReal_univ,
    one_smul] at g
  rw [physical f,no_residual (o.mono fun _ a => a.1),reference]
  linarith only [g]

theorem stripe_energy (w : 2 ≤ n) (J : ℝ) (p : 0 < k) (v : Bool) (y : Phase k)
    (r : tile n x = sample p v y) :
    hamiltonian n J x = area n * value J k := by
  rw [identify w,PeriodicEnergy.formula,evaluation J p v y r,reference,shift_constant]
  ring

theorem compatibility (w : 2 ≤ n) (d : 2*k ∣ n+1) (J : ℝ) (p : 0 < k) (v : Bool) :
    hamiltonian n J (stripe p v) / area n = value J k := by
  rw [stripe,stripe_energy w J p v _ (valid p d v _),mul_div_cancel_left₀ _ (area_pos n).ne']

theorem preserved (x : Config) (r : optimal J h x) (a : Site) : optimal J h (shift a x) := by
  obtain ⟨k,p,t,v,y,rfl⟩ := r
  exact ⟨k,p,t,v,_,StripeGeometry.translate p v a y⟩

theorem sharp (w : 2 ≤ n) (l : Moments.threshold ≤ J) (b : LinePhase.band false J h)
    (x : Config) :
    area n * value J h ≤ hamiltonian n J x ∧
      (hamiltonian n J x = area n * value J h ↔ optimal J h (tile n x)) := by
  have s : ZeroField.Classifies J (reference J h) (optimal J h) := (ZeroField.selected l b).2
  have c := PeriodicEnergy.exact_bound s preserved n x
  rw [shift_constant,reference,add_sub_cancel_left,← identify w] at c
  exact c

end Dipolar.StripeCell
