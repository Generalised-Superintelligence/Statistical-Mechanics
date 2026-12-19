module

public import Dipolar.OddHarmonic

/-!
# Exact energy of the magnetized competitor

Keeping two walls per period cancels the exchange contribution. Only
the odd multiples of h survive in the long-range part of the energy.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.RunPerturbation Dipolar.StripeEnergy
open Dipolar.StripeMinimum (orbitLaw)
open Dipolar.PlaneEnergy (energy)
open Dipolar.Periodization (kernel)
open Dipolar.AxialSum (along along_nat)

namespace Dipolar.TrialEnergy

def index (h j : ℕ) := h-1 + 2*h*j
def ceiling (h : ℕ) := 2 * ∑' j : ℕ, kernel false (↑((2*j+1)*h : ℕ))

variable {h : ℕ} {J B : ℝ}

theorem step (p : 0 < h) (j : ℕ) : index h j + 1 = (2*j+1)*h := by
  unfold index
  rw [add_right_comm,Nat.sub_add_cancel p]
  ring

theorem injective (p : 0 < h) : Function.Injective (index h) := by
  intro j k e
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 2*h by omega) (Nat.add_left_cancel e)

theorem price_sum (p : 0 < h) : Summable (fun j : ℕ => kernel false (↑((2*j+1)*h : ℕ))) := by
  have a := (KernelBounds.kernel_sum false).comp_injective (injective p)
  simpa only [Function.comp_def,← Nat.cast_one (R:=ℝ),← Nat.cast_add,step p] using a

theorem support (w : 2 ≤ h) (J : ℝ) :
    (∑' n : ℕ, LineOptimum.interaction false J n *
      (if (n+1) % (2*h) = h then 2/(h:ℝ) else 0)) = ceiling h / h := by
  have p : 0 < h := by omega
  rw [← (injective p).tsum_eq]
  · rw [ceiling,mul_comm (2:ℝ),mul_div_assoc,← tsum_mul_right]
    refine tsum_congr fun j => ?_
    have a : index h j ≠ 0 := by unfold index;omega
    have b : (index h j+1)%(2*h) = h := by
      unfold index
      rw [add_right_comm,Nat.sub_add_cancel p,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left b,LineOptimum.interaction,ite_eq_right a,sub_zero,← step p]
    push_cast
    rfl
  · intro n hn
    have l : (n+1) % (2*h) = h := by
      by_contra e
      simp [Function.mem_support, e] at hn
    have t := Nat.mod_add_div (n+1) (2*h)
    rw [l] at t
    exact ⟨(n+1)/(2*h),by unfold index;omega⟩

theorem axial (w : 2 ≤ h) (J : ℝ) :
    lineEnergy (tilted (by omega : 0 < h)) J false -
    lineEnergy (orbitLaw (by omega : 0 < h) false) J false = ceiling h / h := by
  have p : 0 < h := by omega
  let _ := probability p
  let _ := StripeMinimum.probability p false
  unfold lineEnergy LineOptimum.energy
  rw [← (LineOptimum.energy_sum false J _ _ _).tsum_sub (LineOptimum.energy_sum false J _ _ _),
    ← support w J]
  refine tsum_congr fun n => ?_
  rw [Stationary.line,Stationary.line,← along_nat]
  simp only [along,Bool.false_eq_true,ite_false,OddHarmonic.longitudinal]
  ring

theorem cross (p : 0 < h) (J : ℝ) :
    lineEnergy (tilted p) J true = lineEnergy (orbitLaw p false) J true := by
  let _ := probability p
  let _ := StripeMinimum.probability p false
  refine tsum_congr fun n => ?_
  rw [Stationary.line,Stationary.line,← along_nat]
  simp only [along,ite_true,OddHarmonic.transverse]

theorem trial (w : 2 ≤ h) (b : LinePhase.band false J h) (B : ℝ) :
    energy (tilted b.1) J B = reference J h + (ceiling h - B)/h := by
  have p := b.1
  let _ := probability p
  let _ := StripeMinimum.probability p false
  have a := StripeMinimum.tied p b (Or.inl rfl) false 0
  have z : ∀ᵐ x ∂orbitLaw p false, StripeGeometry.flat x := by
    filter_upwards [StripeMinimum.support p false] with x hx
    obtain ⟨y,rfl⟩ := hx
    exact StripeGeometry.flat_of_profile (StripeGeometry.patterned p false y)
  rw [physical (StripeMinimum.stationary p false),no_residual z] at a
  rw [physical (invariant p),no_residual (flat p),magnetic,cross,sub_div,div_eq_mul_one_div B]
  linarith only [a,axial w J]

end Dipolar.TrialEnergy
