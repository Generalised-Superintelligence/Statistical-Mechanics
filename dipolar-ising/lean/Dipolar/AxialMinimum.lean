module

public import Dipolar.UniformField

/-!
# The unique length at the accumulation point

The same corner inequality as for checkerboard rectangles
compares all heights with two. A positive linear term makes
the comparison strict as soon as the height exceeds two.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground Dipolar.ReversalEnergy Dipolar.OpenHamiltonian
open Dipolar.PeriodizeChange Dipolar.TiledSquare Dipolar.SpectralLaw
open Dipolar.IntervalPairs (pairs)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.CheckerSelection (single)
open scoped Classical
open Dipolar.LimitStripe (base read)
open Dipolar.Moments (threshold)
open Dipolar.LimitEnergy
open Dipolar.PlaneEnergy (sign_add sign_square)
open Dipolar.SpectralGap (sign)
namespace Dipolar.AxialMinimum

variable {D : Finset Site} {y : Config} {p : Site} {n : ℕ}

def pair (y : Config) := ∃ p, reversal base y (boxAt p 1 2)

theorem centered : TiedBackground.centered base := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  change mid base (i,j) (k,l) = mid base (0,0) (k,l)
  simp only [mid,Prod.mk_add_mk,show -((k,l):Site) = (-k,-l) by rfl,add_zero,
    LimitStripe.read,sign_add,SpectralGap.sign_neg,SpectralGap.sign_zero]
  linear_combination 2 * sign l * sign_square j

theorem field : UniformField.constant threshold spinCost base := by
  have a : LineGain.choice threshold 0 := Or.inl ⟨rfl,le_rfl⟩
  have e : Exact threshold (CheckerBound.reference threshold 0) LimitStripe.backgrounds :=
    fun _ _ inv q => CheckerLaw.sufficient inv a (q.mono LimitStripe.optimal) 0
  rw [← LimitEnergy.reference]
  exact UniformField.periodic LimitStripe.shifts e ⟨_,rfl⟩ LimitStripe.periodic centered

theorem alternating (p : Site) (n : ℕ) : RectangleFlip.alternating base (boxAt p 1 n) := by
  have k (i : Site) (h : i ∈ boxAt p 1 n) : PlaneEnergy.neel i * spin i base = sign p.1 := by
    obtain ⟨i,j⟩ := i
    simp only [boxAt,mem_product,mem_Ico] at h
    have e : i = p.1 := by omega
    simp only [PlaneEnergy.neel,LimitStripe.read,mul_assoc,sign_square,mul_one,e]
  exact fun i a j b => (k i a).trans (k j b).symm

theorem vertical (v : 0 < n) (g : Agrees D base y) (f : reversal base y (boxAt p 1 n)) :
    difference threshold D base y =
      n * edgeCost threshold + side n + 2*corner 1 n - 4*(threshold-c₁) := by
  rw [UniformField.rectangle field (by decide : 0 < 1) v g f (alternating _ _),
    RectangleSplit.split,LimitEnergy.auxiliary]
  push_cast
  ring

theorem double : pairCost threshold =
    2 * edgeCost threshold + side 2 + 2*corner 1 2 - 4*(threshold-c₁) := by
  rw [pairCost]
  linarith only [LimitEnergy.auxiliary,ThinCost.pair]

theorem equal (g : Agrees D base y) (e : pair y) :
    difference threshold D base y = pairCost threshold := by
  obtain ⟨_,t⟩ := e
  rw [vertical (by decide : 0 < 2) g t,double,Nat.cast_ofNat]

theorem minimum (g : Agrees D base y) (z : y ≠ base) :
    pairCost threshold ≤ difference threshold D base y ∧
    (difference threshold D base y = pairCost threshold ↔ pair y) := by
  by_cases e : pair y
  · rw [equal g e]
    exact ⟨le_rfl,iff_of_true rfl e⟩
  suffices a : pairCost threshold < difference threshold D base y from ⟨a.le,iff_of_false a.ne' e⟩
  rcases lt_or_ge (difference threshold D base y) (3021/2000) with h|h
  · obtain ⟨p,n,v,f,b⟩ := LimitReduction.segment g z h
    have l : n ≠ 2 := fun t => e ⟨p,t ▸ f⟩
    by_cases u : n = 1
    · subst n
      rw [UniformField.rectangle field (by decide : 0 < 1) (by decide : 0 < 1) g f b,
        amount,NeelShapes.dot]
      push_cast
      linarith only [LimitEnergy.preferred]
    have t : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    rw [vertical v g f,double]
    linarith only [mul_lt_mul_of_pos_right t LimitEnergy.positive,
      ThinCost.side_min v,ThinCost.corner_min (by decide : 0 < 1) v]
  exact LimitEnergy.cutoff.trans_le h

end Dipolar.AxialMinimum
