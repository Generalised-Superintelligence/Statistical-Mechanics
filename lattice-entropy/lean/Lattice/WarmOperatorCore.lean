module

public import Lattice.WarmCutCenter

@[expose] public section

noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped Classical lp InnerProductSpace
open Lattice.WarmCut Lattice.SiteMask
open Lattice.Symbol
open Lattice.LatticeFourier (op)

namespace Lattice.WarmOperator

variable {G : Type*}

theorem split_one (E : Finset G) : splitAt E (1 : Operator G) = 1 := by
  unfold splitAt trim
  rw [mul_one,mul_one,WarmCut.mask_mul,WarmCut.mask_mul,Set.inter_self,Set.inter_self,mask_compl]
  abel

theorem split_sub (E : Finset G) (X Y : Operator G) :
    splitAt E (X-Y) = splitAt E X - splitAt E Y := by
  unfold splitAt
  rw [trim_sub,trim_sub]
  abel

theorem split_smul (E : Finset G) (X : Operator G) (r : ℝ) :
    splitAt E (r • X) = r • splitAt E X := by
  ext x : 1
  simp only [splitAt,add_apply,trim_apply,smul_apply,map_smul_of_tower,smul_add]

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- Undoing the affine centering recovers the original occupation. -/
theorem uncenter (ha : Occupation a) :
    ((2:ℝ)⁻¹) • (1 + center ha) = op ha := by
  unfold center
  rw [show (1:Operator (d → ℤ)) + ((2:ℝ) • op ha - 1) = (2:ℝ) • op ha by abel,
    smul_smul]
  norm_num

/-- Centering and the spatial split commute after undoing the affine
change of variables. -/
theorem uncenter_split (ha : Occupation a) (E : Finset (d → ℤ)) :
    ((2:ℝ)⁻¹) • (1 + splitAt E (center ha)) = splitAt E (op ha) := by
  unfold center
  rw [split_sub,split_smul,split_one,
    show (1:Operator (d → ℤ)) + ((2:ℝ) • splitAt E (op ha) - 1) =
      (2:ℝ) • splitAt E (op ha) by abel,smul_smul]
  norm_num

#print axioms uncenter_split

end Lattice.WarmOperator
