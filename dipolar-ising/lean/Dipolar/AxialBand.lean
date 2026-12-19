module

public import Dipolar.AxialField

/-!
# Interpolation in the first ordinary band

It suffices to know the singleton classification at the right end.
A nonpositive slope is controlled there. A positive slope is at
least four, so the pair estimate at the left end applies.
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
open Dipolar.FirstBand (s)
open Dipolar.AxialField (point point_cost pair_cost)
open Dipolar.AxialMinimum (pair)
namespace Dipolar.AxialBand

def cut := 1 - spinCost/4
def level (J : ℝ) := min (pairCost J) spinCost
def winner (J : ℝ) (y : Config) := (pair y ∧ J ≤ cut) ∨ (point y ∧ cut ≤ J)

def right := ∀ {D : Finset Site} {y : Config}, Agrees D base y → y ≠ base → ¬ point y →
    spinCost < difference (s 1) D base y

variable {D : Finset Site} {y : Config} {J : ℝ}

theorem inside : threshold < cut ∧ cut < s 1 := by
  have p := LimitEnergy.preferred
  rw [pairCost] at p
  rw [cut,FirstBand.first]
  constructor
  · linarith only [p]
  linarith only [FirstSquare.curvature,FirstSquare.combination,LimitEnergy.tied,
    NeelThresholds.bounds.1,NeelThresholds.left,FirstKernel.first]

theorem left_iff (J : ℝ) : pairCost J = level J ↔ J ≤ cut := by
  rw [level,eq_comm,min_eq_left_iff,pairCost,cut]
  constructor <;> intro h <;> linarith only [h]

theorem right_iff (J : ℝ) : spinCost = level J ↔ cut ≤ J := by
  rw [level,eq_comm,min_eq_right_iff,pairCost,cut]
  constructor <;> intro h <;> linarith only [h]

theorem steep (p : threshold ≤ J) (g : Agrees D base y) (z : y ≠ base)
    (e : ¬ pair y) (a : 4 ≤ FlipSlope.slope D base y) :
    pairCost J < difference J D base y := by
  obtain ⟨u,v⟩ := AxialMinimum.minimum g z
  have h := lt_of_le_of_ne u (Ne.symm (mt v.mp e))
  rw [FlipSlope.affine D base y J threshold]
  rw [pairCost] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr p)]

theorem minimum (t : right) (p : threshold ≤ J) (q : J ≤ s 1) (g : Agrees D base y) (z : y ≠ base) :
    level J ≤ difference J D base y ∧ (difference J D base y = level J ↔ winner J y) := by
  have u : level J ≤ pairCost J := min_le_left _ _
  have v : level J ≤ spinCost := min_le_right _ _
  have w : winner J y → difference J D base y = level J := by
    rintro (⟨a,b⟩|⟨a,b⟩)
    · exact (pair_cost g a J).trans ((left_iff J).mpr b)
    exact (point_cost g a J).trans ((right_iff J).mpr b)
  by_cases a : pair y
  · rw [pair_cost g a J] at w ⊢
    exact ⟨u,fun e => .inl ⟨a,(left_iff J).mp e⟩,w⟩
  by_cases b : point y
  · rw [point_cost g b J] at w ⊢
    exact ⟨v,fun e => .inr ⟨b,(right_iff J).mp e⟩,w⟩
  suffices h : level J < difference J D base y from ⟨h.le,fun e => False.elim (h.ne' e),w⟩
  rcases FlipSlope.dichotomy g with f|f
  · rw [FlipSlope.affine D base y J (s 1)]
    exact (v.trans_lt (t g z b)).trans_le (le_add_of_nonneg_right
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr q) f))
  exact u.trans_lt (steep p g z a f)

theorem realize (x : Config) (R : Finset Site) (p : R.Nonempty) :
    ∃ y, Agrees R x y ∧ y ≠ x ∧ reversal x y R := by
  let y : Config := fun i => if i ∈ R then !(x i) else x i
  have f : reversal x y R := by
    intro i
    by_cases h : i ∈ R <;> simp [y,h]
  obtain ⟨i,h⟩ := p
  exact ⟨y,(fun j k => not_ne_iff.mp (mt (f j).mp k)),fun t => (f i).mpr h (congrFun t i),f⟩

theorem attained (J : ℝ) :
    ∃ D y, Agrees D base y ∧ y ≠ base ∧ difference J D base y = level J := by
  rcases le_total J cut with l|l
  · obtain ⟨y,g,z,f⟩ := realize base (boxAt 0 1 2) ⟨0,by simp [boxAt]⟩
    exact ⟨_,y,g,z,(pair_cost g ⟨0,f⟩ J).trans ((left_iff J).mpr l)⟩
  obtain ⟨y,g,z,f⟩ := realize base (boxAt 0 1 1) ⟨0,by simp [boxAt]⟩
  exact ⟨_,y,g,z,(point_cost g ⟨0,f⟩ J).trans ((right_iff J).mpr l)⟩

end Dipolar.AxialBand
