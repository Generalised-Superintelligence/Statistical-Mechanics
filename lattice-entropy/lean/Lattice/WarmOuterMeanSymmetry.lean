module

public import Lattice.WarmOuterMeanCore

/-!
# Reversal of the displacements

For a real symbol, negating every step conjugates the Fourier weight.
It consequently leaves the real part of the walk sum invariant.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
open UnitAddTorus
open Lattice.Symbol
namespace Lattice.WarmOuterMean

variable {d : Type*} [Fintype d]

theorem closedMass_neg {ι : Type*} [Fintype ι] (a : UnitAddTorus d → ℝ)
    (z : ι → d → ℤ) :
    ColdMean.closedMass (coeff a) (-z) = conj (ColdMean.closedMass (coeff a) z) := by
  have e : (∑ i, (-z) i)= -(∑ i, z i) := Finset.sum_neg_distrib _
  unfold ColdMean.closedMass
  rw [e,neg_eq_zero]
  by_cases h : ∑ i, z i=0
  · simp only [h,ite_true,ColdWalk.mass,Pi.neg_apply,hermitian,Complex.star_def,map_prod]
  · simp [h]

theorem real_tsum_neg {ι : Type*} [Fintype ι] (a : UnitAddTorus d → ℝ)
    (f : (ι → d → ℤ) → ℝ)
    (hf : Summable (fun z => ColdMean.closedMass (coeff a) z * (f z:ℂ))) :
    (∑' z, ColdMean.closedMass (coeff a) z * (f (-z):ℂ)).re =
      (∑' z, ColdMean.closedMass (coeff a) z * (f z:ℂ)).re := by
  let g (z : ι → d → ℤ) := ColdMean.closedMass (coeff a) z * (f z:ℂ)
  have hconj : (∑' z, conj (g z)) = conj (∑' z, g z) := by
    exact (Complex.conjCLE.toContinuousLinearMap.map_tsum hf).symm
  have e : ∀ z : ι → d → ℤ,
      ColdMean.closedMass (coeff a) z * (f (-z):ℂ) = conj (g (-z)) := by
    intro z
    simp only [g,map_mul,closedMass_neg,Complex.conj_conj,Complex.conj_ofReal]
  simp_rw [e]
  rw [show (∑' z : ι → d → ℤ, conj (g (-z))) =
        ∑' z : ι → d → ℤ, conj (g z) from (Equiv.neg _).tsum_eq (fun z => conj (g z)),
    hconj,Complex.conj_re]

#print axioms closedMass_neg
#print axioms real_tsum_neg

end Lattice.WarmOuterMean

namespace Lattice.WarmOuterMean

open Lattice.Atoms

variable {ι G : Type*} [AddCommGroup G]

theorem offsetList_neg (z : ι → G) (l : List (Finset ι)) (x : G) :
    ColdLoss.offsetList (-z) l (-x) = (ColdLoss.offsetList z l x).map Neg.neg := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    have e : ColdWalk.step (-z) b = -ColdWalk.step z b := Finset.sum_neg_distrib _
    simp only [ColdLoss.offsetList,List.map_cons,e,← neg_add,ih]

theorem offsets_neg (z : ι → G) (l : List (Finset ι)) :
    ColdLoss.offsets (-z) l = (ColdLoss.offsets z l).image Neg.neg := by
  unfold ColdLoss.offsets
  have e := offsetList_neg z l (0:G)
  rw [neg_zero] at e
  rw [e]
  ext v
  simp

variable {d : Type*} [Fintype d]

theorem vectors_neg (z : ι → d → ℤ) (l : List (Finset ι)) :
    ColdLoss.vectors (-z) l = (ColdLoss.vectors z l).image Neg.neg := by
  simp only [ColdLoss.vectors,offsets_neg,Finset.image_image]
  congr 1
  funext x
  exact (ColdLoss.vecMap d).map_neg x

#print axioms vectors_neg

end Lattice.WarmOuterMean
