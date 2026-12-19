module

public import Dipolar.NeelBoundary

/-!
# The three possible cheapest changes in the Néel state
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
namespace Dipolar.NeelShapes

def pair := 2*single - 4*(1-c₁)
def oneCost (J : ℝ) := single + 8*(c₁-J)
def twoCost (J : ℝ) := pair + 12*(c₁-J)
def fourCost (J : ℝ) := cost + 16*(c₁-J)

def one (y : Config) := ∃ i, reversal (phase 1) y (boxAt i 1 1)
def two (y : Config) := ∃ i, reversal (phase 1) y (boxAt i 2 1) ∨ reversal (phase 1) y (boxAt i 1 2)
def four (y : Config) := ∃ i, reversal (phase 1) y (boxAt i 2 2)

variable {J : ℝ} {D : Finset Site} {y : Config}

theorem dot : internal 1 1 = 0 := by
  have z (i : ℤ) (h : i ≠ 0) : IntervalPairs.pairs 1 i = 0 := by
    have k : IntervalPairs.overlap 1 i = 0 := Nat.sub_eq_zero_of_le (Int.natAbs_pos.mpr h)
    rw [IntervalPairs.pairs,k,Nat.cast_zero,zero_mul]
  rw [internal,tsum_eq_single (0:Site),OpenHamiltonian.origin,zero_mul]
  intro a h
  by_cases u : a.1 = 0
  · have v : a.2 ≠ 0 := fun l => h (Prod.ext u l)
    rw [z _ v,mul_zero,mul_zero]
  rw [z _ u,zero_mul,mul_zero]

theorem adjacent : amount 2 1 = pair ∧ amount 1 2 = pair := by
  have e : amount 2 1 = amount 1 2 := by
    rw [RectangleSplit.split,RectangleSplit.split,ThinCost.exchange]
    ring
  rw [e,amount,ThinCost.one_pair,pair]
  push_cast
  constructor <;> ring

theorem one_eq (g : Agrees D (phase 1) y) (v : one y) (J : ℝ) :
    difference J D (phase 1) y = oneCost J := by
  obtain ⟨_,f⟩ := v
  rw [NeelBoundary.rectangle (by decide : 0 < 1) (by decide : 0 < 1) g f,amount,dot,oneCost]
  push_cast
  ring

theorem two_eq (g : Agrees D (phase 1) y) (v : two y) (J : ℝ) :
    difference J D (phase 1) y = twoCost J := by
  obtain ⟨_,f|f⟩ := v
  · rw [NeelBoundary.rectangle (by decide : 0 < 2) (by decide : 0 < 1) g f,adjacent.1,twoCost]
    push_cast
    ring
  rw [NeelBoundary.rectangle (by decide : 0 < 1) (by decide : 0 < 2) g f,adjacent.2,twoCost]
  push_cast
  ring

theorem four_eq (g : Agrees D (phase 1) y) (v : four y) (J : ℝ) :
    difference J D (phase 1) y = fourCost J := by
  obtain ⟨_,f⟩ := v
  rw [NeelBoundary.rectangle (by decide : 0 < 2) (by decide : 0 < 2) g f,RectangleGap.square,fourCost]
  push_cast
  ring

theorem large (j : J ≤ c₁) (g : Agrees D (phase 1) y) (z : y ≠ phase 1)
    (a : ¬one y) (b : ¬two y) (c : ¬four y) :
    fourCost J < difference J D (phase 1) y := by
  obtain ⟨R,r,f⟩ := NeelBoundary.support g z
  have e : ¬∃ i, True ∧ y = BlockDefect.flip (phase 1) i := by
    rintro ⟨i,_,rfl⟩
    apply c
    refine ⟨i,?_⟩
    rw [FirstExcitation.box]
    exact fun _ => BlockDefect.different
  have t := (FirstExcitation.isolated (h:=1) (.inl rfl)
    (fun i => iff_true_intro (FirstExcitation.one i))).2 D y g z e
  have l : 4 ≤ ExitCount.count R := by
    by_contra! k
    rcases ExitCount.classify r k with ⟨i,u⟩|⟨i,u|u⟩
    · exact a ⟨i,u ▸ f⟩
    · exact b ⟨i,.inl (u ▸ f)⟩
    · exact b ⟨i,.inr (u ▸ f)⟩
  rw [NeelBoundary.compare f g,fourCost]
  have w : (4:ℝ) ≤ ExitCount.count R := by exact_mod_cast l
  linarith only [t,FirstExcitation.positive,mul_le_mul_of_nonneg_right w (sub_nonneg.mpr j)]

theorem realize (m n : ℕ) (p : 0 < m) (q : 0 < n) :
    ∃ D y, Agrees D (phase 1) y ∧ y ≠ phase 1 ∧ reversal (phase 1) y (boxAt 0 m n) := by
  let D := boxAt 0 m n
  let y : Config := fun i => if i ∈ D then !(phase 1 i) else phase 1 i
  have f : reversal (phase 1) y D := by
    intro i
    by_cases h : i ∈ D <;> simp [y,h]
  have s : (0:Site) ∈ D := by simp [D,boxAt,p,q]
  exact ⟨D,y,(fun i k => not_ne_iff.mp (mt (f i).mp k)),fun t => (f 0).mpr s (congrFun t 0),f⟩

end Dipolar.NeelShapes
