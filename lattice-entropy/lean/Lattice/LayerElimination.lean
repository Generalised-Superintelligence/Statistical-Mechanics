module

public import Lattice.LayerSchurSector
public import Lattice.ResponseDerivative
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Exact layer elimination for finite layer restrictions

The infinite strict lower half-space has already been eliminated in
operator norm on the complex strip. Restricting to finitely many sites
in the tangent layer preserves both that identity and its first
derivative. Its remaining occupation operator is a positive contraction.
-/

@[expose] public section
noncomputable section
open scoped Classical InnerProductSpace ComplexOrder
open Set Filter Topology ContinuousLinearMap MeasureTheory
open Lattice.LayerFactor (Operator point layer strict)
open Lattice.LayerSchur (Schur diagonal)
open Lattice.LayerResponse (restrict entry tangent)
open Lattice.LatticeFourier (op)
open Lattice.Symbol (sea)
open Lattice.SectorInverse (tilt)
namespace Lattice.LayerElimination

variable {G : Type*}

theorem mask_point (S : Set G) (i : G) (hi : i ∈ S) : SiteMask.mask S (point i) = point i := by
  apply Subtype.ext
  funext j
  simp only [SiteMask.mask_apply,LayerFactor.point_apply]
  by_cases hj : j ∈ S
  · simp [hj]
  · have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
    simp [hj,ne]

theorem restrict_mask (E : Finset G) (S : Set G) (h : (E : Set G) ⊆ S) (A : Operator G) :
    restrict E (SiteMask.mask S * A * SiteMask.mask S) = restrict E A := by
  apply Matrix.ext
  intro i j
  have ai := mask_point S i.1 (h i.2)
  have aj := mask_point S j.1 (h j.2)
  have hs := ContinuousLinearMap.isSelfAdjoint_iff'.mp (SiteMask.selfAdjoint S)
  simp only [LayerResponse.restrict,entry,mul_apply_eq_comp,aj]
  rw [← adjoint_inner_left,hs,ai]

variable {d : Type*} [Fintype d]
variable {Ω : Set (UnitAddTorus d)} (m : MeasurableSet Ω)
variable (φ : (d → ℤ) →+ ℝ)

abbrev P : Operator (d → ℤ) := SiteMask.mask (strict φ)
abbrev Q : Operator (d → ℤ) := SiteMask.mask (layer φ)
abbrev T : Operator (d → ℤ) := op (sea m)
abbrev compressed : Operator (d → ℤ) := Q φ * T m * Q φ

theorem compressed_schur (z : ℂ) (hz : |z.im| < Real.pi) :
    Q φ * Schur (P φ) (1+(Complex.exp z-1) • T m) * Q φ =
      Q φ * NormedSpace.exp (z • compressed m φ) * Q φ :=
  LayerSchur.filled_elimination m φ z hz

theorem compressed_tangent (z : ℂ) (hz : |z.im| < Real.pi) :
    Q φ * tangent (P φ) (1+(Complex.exp z-1) • T m) (Complex.exp z • T m) * Q φ =
      Q φ * (compressed m φ * NormedSpace.exp (z • compressed m φ)) * Q φ := by
  have u := LayerSchur.diagonal_isUnit (sea m) φ hz
  rw [LayerSchur.filled_exp m z] at u
  have e : ∀ᶠ w : ℂ in 𝓝 z, |w.im| < Real.pi :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hz
  exact ResponseDerivative.compressed_exponential (P φ) (Q φ) (T m) z u
    (e.mono (fun w hw => compressed_schur m φ w hw))

theorem schur_restriction (E : Finset (d → ℤ)) (h : (E : Set (d → ℤ)) ⊆ layer φ)
    (z : ℂ) (hz : |z.im| < Real.pi) :
    restrict E (Schur (P φ) (1+(Complex.exp z-1) • T m)) =
      restrict E (NormedSpace.exp (z • compressed m φ)) := by
  calc
    _ = restrict E (Q φ * Schur (P φ) (1+(Complex.exp z-1) • T m) * Q φ) :=
      (restrict_mask E (layer φ) h _).symm
    _ = restrict E (Q φ * NormedSpace.exp (z • compressed m φ) * Q φ) :=
      congrArg (restrict E) (compressed_schur m φ z hz)
    _ = _ := restrict_mask E (layer φ) h _

theorem tangent_restriction (E : Finset (d → ℤ)) (h : (E : Set (d → ℤ)) ⊆ layer φ)
    (z : ℂ) (hz : |z.im| < Real.pi) :
    restrict E (tangent (P φ) (1+(Complex.exp z-1) • T m) (Complex.exp z • T m)) =
      restrict E (compressed m φ * NormedSpace.exp (z • compressed m φ)) := by
  calc
    _ = restrict E (Q φ * tangent (P φ) (1+(Complex.exp z-1) • T m) (Complex.exp z • T m) * Q φ) :=
      (restrict_mask E (layer φ) h _).symm
    _ = restrict E (Q φ * (compressed m φ * NormedSpace.exp (z • compressed m φ)) * Q φ) :=
      congrArg (restrict E) (compressed_tangent m φ z hz)
    _ = _ := restrict_mask E (layer φ) h _

theorem compressed_norm : ‖compressed m φ‖ ≤ 1 := by
  have p := SiteMask.norm_mask_le (layer φ)
  have q := LatticeFourier.op_norm (sea m)
  calc
    ‖compressed m φ‖ ≤ ‖Q φ*T m‖*‖Q φ‖ := norm_mul_le _ _
    _ ≤ (‖Q φ‖*‖T m‖)*‖Q φ‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 := by
      have k := mul_le_mul p q (norm_nonneg (T m)) (show (0:ℝ) ≤ 1 by norm_num)
      have k' : ‖Q φ‖*‖T m‖ ≤ 1 := by simpa only [one_mul] using k
      have r := mul_le_mul k' p (norm_nonneg (Q φ)) (show (0:ℝ) ≤ 1 by norm_num)
      simpa only [one_mul] using r

theorem compressed_positive : (compressed m φ).IsPositive := by
  let X := T m ∘L Q φ
  have eq : X.adjoint ∘L X = compressed m φ := by
    rw [show X.adjoint = Q φ ∘L T m by
      dsimp only [X]
      rw [adjoint_comp,LatticeFourier.selfAdjoint,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (SiteMask.selfAdjoint _)]]
    apply ContinuousLinearMap.ext
    intro x
    change (Q φ) (T m (T m (Q φ x))) = (Q φ) (T m (Q φ x))
    exact congrArg (Q φ) (DFunLike.congr_fun (LatticeFourier.projection m) (Q φ x))
  rw [← eq]
  exact isPositive_adjoint_comp_self X

theorem compressed_complement_positive : (1-compressed m φ).IsPositive :=
  ContinuousLinearMap.le_def.mp
    ((CStarAlgebra.norm_le_one_iff_of_nonneg (compressed m φ)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (compressed_positive m φ))).mp
        (compressed_norm m φ))

#print axioms schur_restriction
#print axioms tangent_restriction
#print axioms compressed_positive
#print axioms compressed_complement_positive

end Lattice.LayerElimination
