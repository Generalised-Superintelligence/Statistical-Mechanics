module

public import Lattice.ColdPad
public import Lattice.SiteMask

/-!
# Finite coordinate projections and modulated frames
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
open Lattice.ColdRank
open Lattice.LatticeFourier (Torus basis)
open Lattice.Symbol
open UnitAddTorus
open Lattice.ColdCutoff (cutoff phase lifted)
open Lattice.ColdDecay (c)
open Continuum.Multipliers (Acts)
open Lattice.ColdPad
namespace Lattice.ColdProjection

variable {d : Type*} [Fintype d] {r : ℝ}

theorem ext {X Y : Torus d →L[ℂ] Torus d}
    (g : ∀ i j, ⟪basis d i,X (basis d j)⟫_ℂ = ⟪basis d i,Y (basis d j)⟫_ℂ) :
    X = Y := by
  have b (j : d → ℤ) : X (basis d j) = Y (basis d j) := by
    apply (basis d).repr.injective
    apply Subtype.ext
    funext i
    exact ((basis d).repr_apply_apply _ i).trans
      ((g i j).trans ((basis d).repr_apply_apply _ i).symm)
  apply ContinuousLinearMap.ext
  intro x
  have l := X.hasSum ((basis d).hasSum_repr x)
  have u := Y.hasSum ((basis d).hasSum_repr x)
  exact l.unique (u.congr_fun fun i => by rw [map_smul,map_smul,b])

def proj (A : Finset (d → ℤ)) : Torus d →L[ℂ] Torus d :=
  ∑ i ∈ A, rankOne ℂ (basis d i) (basis d i)

theorem proj_inner (A : Finset (d → ℤ)) (x : Torus d) (i : d → ℤ) :
    ⟪basis d i,proj A x⟫_ℂ = if i ∈ A then ⟪basis d i,x⟫_ℂ else 0 := by
  simp only [proj,sum_apply,inner_sum,rankOne_apply,inner_smul_right,
    orthonormal_iff_ite.mp (basis d).orthonormal,mul_ite,mul_one,mul_zero,sum_ite_eq]

theorem repr_proj (A : Finset (d → ℤ)) (x : Torus d) :
    (basis d).repr (proj A x) = SiteMask.mask (A : Set (d → ℤ)) ((basis d).repr x) := by
  apply Subtype.ext
  funext i
  rw [HilbertBasis.repr_apply_apply,proj_inner,SiteMask.mask_apply,
    HilbertBasis.repr_apply_apply,Finset.mem_coe]
  split_ifs <;> rfl

theorem proj_bound (A : Finset (d → ℤ)) : ‖proj A‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,← (basis d).repr.norm_map (proj A x),repr_proj,← (basis d).repr.norm_map x]
  exact SiteMask.contract _ _

theorem factor (b : d → ℝ) (p : 0 < r) (A : Finset (d → ℤ)) (t : d → ℝ) :
    frame b p A t = modulation b p t * proj A * (modulation b p t).adjoint := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [frame,proj,sum_apply,rankOne_apply,mul_apply_eq_comp,map_sum,map_smul,
    adjoint_inner_right,row]

theorem frame_bound (b : d → ℝ) (p : 0 < r) (A : Finset (d → ℤ)) (t : d → ℝ) :
    ‖frame b p A t‖ ≤ 1 := by
  rw [factor]
  have m := norm_bound b p t
  have f : ‖modulation b p t * proj A‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_bound _)).trans m)
  apply (norm_mul_le _ _).trans
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) f).trans m

#print axioms frame_bound

end Lattice.ColdProjection
