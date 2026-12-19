module

public import Dipolar.StripeCounting

/-!
# Limit of minimum torus energies through all integer side lengths

An optimal infinite stripe supplies an open-square sample of any
size. Repeating that sample need not preserve its preferred period,
but the discrepancy per site tends to zero uniformly in the sample.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.SpectralLaw Dipolar.TorusHamiltonian Dipolar.StripeCell
open Dipolar.StripeLaw Dipolar.PlaneEnergy
open Dipolar.OpenHamiltonian (density)

namespace Dipolar.PeriodicLimit

def energySet (J : ℝ) (n : ℕ) := Set.range (fun x => hamiltonian n J x / area n)
def minimum (J : ℝ) (n : ℕ) := sInf (energySet J n)

variable {J : ℝ} {n h : ℕ}

theorem formula (w : 2 ≤ n) (J : ℝ) (x : Config) :
    hamiltonian n J x / area n = energy (law n x) J 0 - StripeEnergy.constant J := by
  rw [identify w,PeriodicEnergy.formula,shift_constant,mul_div_cancel_left₀ _ (area_pos n).ne']

theorem same (w : 2 ≤ n) (J : ℝ) {x y : Config} (e : tile n x = tile n y) :
    hamiltonian n J x / area n = hamiltonian n J y / area n := by
  rw [formula w,formula w,law,law,e]

theorem finite (w : 2 ≤ n) (J : ℝ) : (energySet J n).Finite := by
  let repeatCell (u : ↥(box n) → Bool) : Config := fun i => u ⟨wrap n i,mem n i⟩
  let E (u : ↥(box n) → Bool) := hamiltonian n J (repeatCell u) / area n
  refine (Set.finite_range E).subset ?_
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => x i, same w J ?_⟩
  funext i
  simp only [repeatCell,tile,Function.comp_apply,fixed (mem n i)]

theorem attained (w : 2 ≤ n) (J : ℝ) : ∃ x, hamiltonian n J x / area n = minimum J n := by
  have p : (energySet J n).Nonempty := Set.range_nonempty _
  exact (finite w J).isClosed.csInf_mem p (finite w J).bddBelow

theorem lower (w : 2 ≤ n) (l : Moments.threshold ≤ J) (b : LinePhase.band false J h) :
    value J h ≤ minimum J n := by
  obtain ⟨x,e⟩ := attained w J
  rw [← e,le_div_iff₀ (area_pos n),mul_comm]
  exact (sharp w l b x).1

theorem upper (w : 2 ≤ n) (J : ℝ) (x : Config) :
    minimum J n ≤ density n x J 0 + BoundaryError.error J n - StripeEnergy.constant J := by
  have t : minimum J n ≤ hamiltonian n J x / area n :=
    csInf_le (finite w J).bddBelow (Set.mem_range_self x)
  rw [formula w] at t
  linarith only [t,(abs_le.mp (BoundaryError.uniform J 0 n x)).2]

theorem limit (l : Moments.threshold ≤ J) (b : LinePhase.band false J h) :
    Tendsto (minimum J) atTop (𝓝 (value J h)) := by
  have g := ZeroField.selected l b
  obtain ⟨x,t⟩ := g.2.2.1
  have a := g.2.2.2.1 x t (fun _ => 0)
  simp only [shift_zero] at a
  have r := (a.add (BoundaryError.tends_to_zero J)).sub_const (StripeEnergy.constant J)
  rw [add_zero,StripeEnergy.reference,add_sub_cancel_left] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    ((eventually_ge_atTop 2).mono fun _ w => lower w l b)
    ((eventually_ge_atTop 2).mono fun _ w => upper w J x)

end Dipolar.PeriodicLimit
