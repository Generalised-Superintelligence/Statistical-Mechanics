module

public import Lattice.FlowHessian
public import Lattice.SiteTraceMatrix

/-!
# The exact variance amplitude for two disjoint changes
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.Symbol Lattice.CropBox
namespace Lattice.FlowVariance

variable {d : Type*} [Fintype d] {X Y Z : Finset (Grid d)}

def overlap (a : UnitAddTorus d → ℝ) (X Y : Finset (Grid d)) :=
  ∑ i ∈ X, ∑ j ∈ Y, Complex.normSq (coeff a (j-i))

theorem swap (a : UnitAddTorus d → ℝ) (X Y : Finset (Grid d)) :
    overlap a Y X = overlap a X Y := by
  unfold overlap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← neg_sub j i,hermitian,Complex.star_def,Complex.normSq_conj]

theorem union_left (a : UnitAddTorus d → ℝ) (h : Disjoint X Y) (Z : Finset (Grid d)) :
    overlap a (X ∪ Y) Z = overlap a X Z+overlap a Y Z := by
  exact Finset.sum_union h

theorem union_right (a : UnitAddTorus d → ℝ) (Z : Finset (Grid d)) (h : Disjoint X Y) :
    overlap a Z (X ∪ Y) = overlap a Z X+overlap a Z Y := by
  rw [swap,union_left a h,swap a Z X,swap a Z Y]

theorem trace (a : UnitAddTorus d → ℝ) (X : Finset (Grid d)) :
    Sampling.varianceTrace (coeff a) X = X.card*(coeff a 0).re-overlap a X X := by
  rw [Sampling.varianceTrace,Crystal.varianceTrace_eq _ _ (hermitian a),Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul]
  rfl

theorem bulk (q : Finset (Grid d) → ℝ) (c : ℝ)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) :
    mixed (fun A => q A-A.card*c) X Y Z = mixed q X Y Z := by
  rw [mixed,mixed,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
    Finset.card_union_of_disjoint xy,Finset.card_union_of_disjoint xz,Finset.card_union_of_disjoint yz]
  push_cast
  ring

theorem formula (a : UnitAddTorus d → ℝ)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) :
    mixed (Surface.excess a) X Y Z = -2*overlap a X Y := by
  unfold Surface.excess
  rw [bulk _ _ xy xz yz]
  have d' := Finset.disjoint_union_left.mpr ⟨xz,yz⟩
  simp only [mixed,trace,union_left a d',union_left a xy,union_left a xz,union_left a yz,
    union_right a _ d', union_right a _ xy,union_right a _ xz,union_right a _ yz,swap a X Y,
    Finset.card_union_of_disjoint d',Finset.card_union_of_disjoint xy,Finset.card_union_of_disjoint xz,
    Finset.card_union_of_disjoint yz,Nat.cast_add]
  ring

#print axioms formula

end Lattice.FlowVariance
