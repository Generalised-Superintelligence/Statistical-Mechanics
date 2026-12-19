module

public import Dipolar.NeelThresholds

/-!
# Classification of the least change in the Néel band

Both shapes at either change of order are included. Uniqueness
refers to the shape, with no restriction on its position.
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
open Dipolar.NeelShapes Dipolar.NeelThresholds
namespace Dipolar.NeelDiagram

def level (J : ℝ) := min (oneCost J) (min (twoCost J) (fourCost J))
def winner (J : ℝ) (y : Config) :=
  (one y ∧ J ≤ lower) ∨ (two y ∧ lower ≤ J ∧ J ≤ upper) ∨ (four y ∧ upper ≤ J)

variable {J : ℝ} {D : Finset Site} {y : Config}

theorem first (J : ℝ) : oneCost J - twoCost J = 4 * (J-lower) := by
  unfold oneCost twoCost lower
  ring

theorem second (J : ℝ) : twoCost J - fourCost J = 4 * (J-upper) := by
  unfold twoCost fourCost upper
  ring

theorem le (J : ℝ) : level J ≤ oneCost J ∧ level J ≤ twoCost J ∧ level J ≤ fourCost J := by
  exact ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
    (min_le_right ..).trans (min_le_right ..)⟩

theorem one_iff (J : ℝ) : oneCost J = level J ↔ J ≤ lower := by
  constructor
  · intro k
    linarith only [k,first J,(le J).2.1]
  intro k
  exact le_antisymm (le_min le_rfl (le_min (by linarith only [k,first J])
    (by linarith only [k,NeelThresholds.order.2.1,first J,second J]))) (le J).1

theorem two_iff (J : ℝ) : twoCost J = level J ↔ lower ≤ J ∧ J ≤ upper := by
  constructor
  · intro k
    constructor <;> linarith only [k,first J,second J,(le J).1,(le J).2.2]
  rintro ⟨u,v⟩
  exact le_antisymm (le_min (by linarith only [u,first J])
    (le_min le_rfl (by linarith only [v,second J]))) (le J).2.1

theorem four_iff (J : ℝ) : fourCost J = level J ↔ upper ≤ J := by
  constructor
  · intro k
    linarith only [k,second J,(le J).2.1]
  intro k
  exact le_antisymm (le_min (by linarith only [k,NeelThresholds.order.2.1,first J,second J])
    (le_min (by linarith only [k,second J]) le_rfl)) (le J).2.2

theorem minimum (j : J ≤ c₁) (g : Agrees D (phase 1) y) (z : y ≠ phase 1) :
    level J ≤ difference J D (phase 1) y ∧ (difference J D (phase 1) y = level J ↔ winner J y) := by
  have r : difference J D (phase 1) y = level J → winner J y := by
    intro e
    by_cases a : one y
    · exact .inl ⟨a,(one_iff J).mp ((one_eq g a J).symm.trans e)⟩
    by_cases b : two y
    · exact .inr (.inl ⟨b,(two_iff J).mp ((two_eq g b J).symm.trans e)⟩)
    by_cases c : four y
    · exact .inr (.inr ⟨c,(four_iff J).mp ((four_eq g c J).symm.trans e)⟩)
    exact False.elim (((le J).2.2.trans_lt (large j g z a b c)).ne e.symm)
  have q : winner J y → difference J D (phase 1) y = level J := by
    rintro (⟨u,k⟩ | ⟨u,k⟩ | ⟨u,k⟩)
    · exact (one_eq g u J).trans ((one_iff J).mpr k)
    · exact (two_eq g u J).trans ((two_iff J).mpr k)
    · exact (four_eq g u J).trans ((four_iff J).mpr k)
  refine ⟨?_,r,q⟩
  by_cases a : one y
  · exact (le J).1.trans_eq (one_eq g a J).symm
  by_cases b : two y
  · exact (le J).2.1.trans_eq (two_eq g b J).symm
  by_cases c : four y
  · exact (le J).2.2.trans_eq (four_eq g c J).symm
  exact (le J).2.2.trans (large j g z a b c).le

theorem attained (J : ℝ) :
    ∃ D y, Agrees D (phase 1) y ∧ y ≠ phase 1 ∧ difference J D (phase 1) y = level J := by
  rcases le_total J lower with u|u
  · obtain ⟨D,y,g,z,r⟩ := realize 1 1 (by decide) (by decide)
    exact ⟨D,y,g,z,(one_eq g ⟨0,r⟩ J).trans ((one_iff J).mpr u)⟩
  rcases le_total J upper with v|v
  · obtain ⟨D,y,g,z,r⟩ := realize 1 2 (by decide) (by decide)
    exact ⟨D,y,g,z,(two_eq g ⟨0,.inr r⟩ J).trans ((two_iff J).mpr ⟨u,v⟩)⟩
  obtain ⟨D,y,g,z,r⟩ := realize 2 2 (by decide) (by decide)
  exact ⟨D,y,g,z,(four_eq g ⟨0,r⟩ J).trans ((four_iff J).mpr v)⟩

end Dipolar.NeelDiagram
