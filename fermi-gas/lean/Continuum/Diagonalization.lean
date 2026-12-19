module

public import Continuum.HilbertRows
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Hilbert bases consisting of eigenvectors

Choose an orthonormal basis of each eigenspace, including the kernel.
Completeness of their union follows from the compact spectral theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap Module.End Submodule
namespace Continuum.Diagonalization

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem orthogonal {ι : Type*} (V : Submodule ℂ H) (b : HilbertBasis ι ℂ V) {x : H}
    (h : ∀ i, ⟪x,(b i:H)⟫_ℂ = 0) : x ∈ Vᗮ := by
  rw [V.mem_orthogonal]
  intro y hy
  let f := (innerSL ℂ x).comp V.subtypeL
  have w := (b.hasSum_repr ⟨y,hy⟩).mapL f
  have z : HasSum (fun _ : ι => (0:ℂ)) (⟪x,y⟫_ℂ) := by
    refine w.congr_fun fun i => ?_
    rw [map_smul]
    change _ = _ • ⟪x,(b i:H)⟫_ℂ
    rw [h,smul_zero]
  exact inner_eq_zero_symm.mp (z.unique hasSum_zero)

variable {T : H →L[ℂ] H} (c : IsCompactOperator T) (s : T.IsSymmetric)
include c s

theorem basis :
    ∃ (I : Type u) (b : HilbertBasis I ℂ H) (e : I → ℂ), ∀ i, T (b i) = e i • b i := by
  let V := fun z : ℂ => eigenspace T.toLinearMap z
  have a (z : ℂ) : ∃ I : Set (V z), Nonempty (HilbertBasis I ℂ (V z)) := by
    let _ : CompleteSpace (V z) := (T.isClosed_eigenspace z).completeSpace_coe
    obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ (V z)
    exact ⟨I,⟨b⟩⟩
  choose I b using a
  let d := fun z => (b z).some
  let B : (Σ z, I z) → H := fun i => (d i.1 i.2:H)
  have q : Orthonormal ℂ B :=
    s.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun z => (d z).orthonormal)
  have m : (span ℂ (Set.range B))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot c s,← iInf_orthogonal]
    refine le_iInf fun z => ?_
    intro x hx
    apply orthogonal (V z) (d z)
    intro i
    exact inner_left_of_mem_orthogonal (show (d z i:H) ∈ span ℂ (Set.range B)
      from subset_span ⟨⟨z,i⟩,rfl⟩) hx
  refine ⟨_,HilbertBasis.mkOfOrthogonalEqBot q m,Sigma.fst,?_⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.mp (d i.1 i.2).2

end Continuum.Diagonalization
