module

public import Dipolar.ExitCount

/-!
# Energy changes in the Néel pattern

All nearest-neighbour products have the same sign. Moving to
smaller exchange therefore increases the energy of a change
in exact proportion to its boundary.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground (phase)
open Dipolar.GibbsStability (exchange)
open scoped Classical
open Dipolar.PlaneEnergy (neel sign_add sign_square)
open Dipolar.EdgeBoundary (exits)
open Dipolar.CheckerSelection (cost single)
open Dipolar.ReversalEnergy (amount internal)
namespace Dipolar.NeelBoundary

variable {R D : Finset Site} {y : Config} {p i : Site} {m n : ℕ}

theorem support {x y : Config} (g : Agrees D x y) (z : y ≠ x) :
    ∃ R : Finset Site, R.Nonempty ∧ reversal x y R := by
  let R := D.filter (fun i => y i ≠ x i)
  have f : reversal x y R := by
    intro i
    rw [show R = _ from rfl,mem_filter]
    exact ⟨fun t => ⟨by_contra fun k => t (g _ k),t⟩,And.right⟩
  obtain ⟨i,t⟩ := Function.ne_iff.mp z
  exact ⟨R,⟨i,(f i).mp t⟩,f⟩

theorem alternate (R : Finset Site) : alternating (phase 1) R := by
  have e (j : Site) : neel j * spin j (phase 1) = 1 := by
    rw [RectangleSplit.phase_one,neel,mul_mul_mul_comm,sign_square,sign_square,one_mul]
  exact fun i _ j _ => (e i).trans (e j).symm

theorem opposite (a : Site) (i : Site) (v : a = east ∨ a = north) :
    TiedBackground.mid (phase 1) i a = -2 ∧ neel a = -1 := by
  have t : neel a = -1 := by
    rcases v with rfl|rfl <;> simp [neel,SpectralGap.sign_zero,SpectralGap.sign_one]
  refine ⟨?_,t⟩
  rw [TiedBackground.symm (.inl rfl)]
  simp only [TiedBackground.mid,RectangleSplit.phase_one,add_zero,t]
  have e : neel (-a) = neel a := by simp only [neel,Prod.fst_neg,Prod.snd_neg,SpectralGap.sign_neg]
  have l : neel 0 = 1 := by simp [neel,SpectralGap.sign_zero]
  rw [l,e,t]
  norm_num

theorem outgoing (f : reversal (phase 1) y R) (a : Site) (v : a = east ∨ a = north) :
    loss R (phase 1) y a = 4 * (exits R a).card := by
  have t (i : Site) (k : i ∈ R) :
      term (phase 1) y i a = 4 * (if i+a ∉ R then 1 else 0) := by
    obtain ⟨u,e⟩ := opposite a i v
    rw [BlockEnergy.at_site f (alternate _) k,u,e,add_comm a i]
    split_ifs <;> norm_num
  rw [loss,sum_congr rfl t,← mul_sum,sum_boole,exits]

theorem slope (f : reversal (phase 1) y R) :
    FlipSlope.slope R (phase 1) y = -4 * ExitCount.count R := by
  have s : Agrees R (phase 1) y := fun i k => not_ne_iff.mp (mt (f i).mp k)
  rw [FlipSlope.exact_slope s,outgoing f _ (.inl rfl),outgoing f _ (.inr rfl),ExitCount.count]
  push_cast
  ring

theorem compare (f : reversal (phase 1) y R) (g : Agrees D (phase 1) y) (J : ℝ) :
    difference J D (phase 1) y =
      difference c₁ D (phase 1) y + 4 * ExitCount.count R * (c₁-J) := by
  have l : R ⊆ D := fun i h => by_contra fun k => (f i).mpr h (g _ k)
  have s : Agrees R (phase 1) y := fun i k => not_ne_iff.mp (mt (f i).mp k)
  rw [BlockDefect.shrink J l s,BlockDefect.shrink c₁ l s,
    FlipSlope.affine R _ _ J c₁,slope f]
  ring

theorem rectangle (u : 0 < m) (v : 0 < n) (g : Agrees D (phase 1) y)
    (f : reversal (phase 1) y (boxAt p m n)) (J : ℝ) :
    difference J D (phase 1) y = amount m n + 4*((m:ℝ)+n)*(c₁-J) := by
  have a (k : ℤ) : WallSeries.field 1 k J =
      WallSeries.field 1 k c₁ - 4*(J-c₁) := by
    rw [WallSeries.field,WallSeries.field,← Nat.cast_one (R := ℤ),WallProfile.first (by decide : 0 < 1)]
    ring
  have t : BlockEnergy.columns 1 J p.1 m =
      BlockEnergy.columns 1 c₁ p.1 m - m*(4*(J-c₁)) := by
    simp only [BlockEnergy.columns,a,sum_sub_distrib,sum_const,nsmul_eq_mul,Int.card_Ico,
      add_sub_cancel_left,Int.toNat_natCast]
  have q := BlockEnergy.evaluate (by decide : 0 < 1) u v c₁ g f (alternate _)
  rw [ReversalEnergy.evaluate (TiedBackground.member (.inl rfl))
    (TiedBackground.symm (.inl rfl)) g f (alternate _)] at q
  rw [BlockEnergy.evaluate (by decide : 0 < 1) u v J g f (alternate _),t]
  linarith only [q]

end Dipolar.NeelBoundary
