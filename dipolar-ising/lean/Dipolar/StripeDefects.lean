module

public import Dipolar.FirstLoss
public import Dipolar.BlockTest
public import Dipolar.StripeCell

/-!
# Local rigidity at every crossing of two finite stripe widths

A vanishing test forces the configuration onto a periodic square. Its
translation average then attains the minimum, so the equality case of
the ground-state theorem applies to the configuration itself.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.BlockTest Dipolar.LocalLoss Dipolar.FirstBand
open Dipolar.StripeLaw (optimal)
open Dipolar.PlaneKernel (Site)

namespace Dipolar.StripeDefects

variable {h : ℕ} {x : Config}

theorem rigid (w : 1 ≤ h) (z : ∀ i, cost h (shift i x) = 0) :
    optimal (s h) h x := by
  let n := 2*h*(h+1)-1
  have t : tile n x = x :=
    AdjacentPeriod.periodic w (fun i => (zero.mp (z i)).1)
      (fun i => (zero.mp (z i)).2.1)
  have v : ∀ᵐ y ∂law n x, cost h y = 0 := by
    rw [PeriodicEnergy.support,t]
    exact fun i _ => z i
  have u := (ZeroField.crossing w).2.2.2.2 _ inferInstance (invariant n x)
  have r := u.2.mp (LocalLoss.sharp (invariant n x) w v)
  rwa [PeriodicEnergy.invariant_support n x StripeCell.preserved,t] at r

theorem witness (w : 1 ≤ h) : Witness (optimal (s h) h) (gap h) := by
  by_cases k : h = 1
  · subst h
    refine rescale (C:=16000) (by norm_num) FirstLoss.cont FirstLoss.nn ?_
      (fun μ _ i => FirstLoss.estimate μ i)
    intro y f
    apply rigid (by decide)
    intro j
    apply FirstLoss.include_test
    intro i
    rw [shift_add]
    exact f _
  obtain ⟨C,c,m⟩ := estimate (by omega : 2 ≤ h)
  exact rescale c (cont_cost h) (nn h) (fun _ => rigid w) m

theorem crossing (w : 1 ≤ h) : Penalty (optimal (s h) h) (gap h) :=
  penalty (witness w)

end Dipolar.StripeDefects
