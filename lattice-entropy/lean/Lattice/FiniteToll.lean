module

public import Continuum.RankBound

/-!
# A power cost from an injective observation of the range
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace
open Continuum.RankBound (Cost)
namespace Lattice.FiniteToll

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} {q B : ℝ}

omit [CompleteSpace H] in
theorem rows {ι : Type v} [Fintype ι] (x y : ι → H) (hB : 0 < B)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ B)
    (e : ∀ u, A u = ∑ i, ⟪y i,u⟫_ℂ • x i) :
    Cost A q ((Fintype.card ι:ℝ)*B^q) := by
  let z (i : ι) := (B:ℂ)⁻¹ • y i
  have p : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have b (i : ι) : ‖z i‖ ≤ 1 := by
    rw [show z i = _ from rfl,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le]
    exact (inv_mul_le_iff₀ hB).mpr (by simpa using hy i)
  refine ⟨ι,fun _ => B,x,z,⟨fun _ => hB.le,hx,b,(hasSum_fintype _).summable,?_⟩,
    (hasSum_fintype _).summable,?_⟩
  · suffices h : ∑ i, (B:ℂ) • rankOne ℂ (x i) (z i) = A from
      by rw [← h];exact hasSum_fintype _
    ext u : 1
    rw [sum_apply,e]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_apply,rankOne_apply,z,inner_smul_left,map_inv₀,Complex.conj_ofReal,
      smul_smul,mul_inv_cancel_left₀ p]
  · simp [tsum_fintype]

theorem adj (h : Cost A q B) : Cost (adjoint A) q B := by
  obtain ⟨ι,w,x,y,a,b,c⟩ := h
  refine ⟨ι,w,y,x,⟨a.pos,a.right,a.left,a.finite,?_⟩,b,c⟩
  have s : HasSum (fun i => adjoint ((w i : ℂ) • rankOne ℂ (x i) (y i))) (adjoint A) :=
    a.expansion.map (adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] _).toAddEquiv.toAddMonoidHom adjoint.continuous
  simpa only [map_smulₛₗ,Complex.conj_ofReal,adjoint_rankOne] using s

theorem basis_cost {V : Submodule ℂ H} {ι : Type v} [Fintype ι]
    (b : OrthonormalBasis ι ℂ V) (ran : ∀ u, A u ∈ V)
    (hB : 0 < B) (bound : ‖A‖ ≤ B) : Cost A q ((Fintype.card ι:ℝ)*B^q) := by
  let x (i : ι) : H := b i
  have hx (i : ι) : ‖x i‖ ≤ 1 := (b.orthonormal.norm_eq_one i).le
  refine rows x (fun i => adjoint A (x i)) hB hx (fun i => ?_) (fun u => ?_)
  · refine ((adjoint A).le_opNorm _).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans bound
  have e := congrArg V.subtype (b.sum_repr (⟨A u,ran u⟩ : V))
  rw [map_sum] at e
  refine e.symm.trans (Finset.sum_congr rfl (fun i _ => ?_))
  rw [map_smul,OrthonormalBasis.repr_apply_apply,adjoint_inner_left]
  rfl

/-- An injective linear observation on the image controls the cost even
when its inverse is poorly conditioned. Only the norm of A enters. -/
theorem observed {n : ℕ} {V : Submodule ℂ H} (ran : ∀ u, A u ∈ V)
    (fin : FiniteDimensional ℂ V) (size : Module.finrank ℂ V ≤ n)
    (hB : 0 < B) (bound : ‖A‖ ≤ B) : Cost A q ((n:ℝ)*B^q) := by
  let b := (stdOrthonormalBasis ℂ V).reindex
    (Equiv.ulift.{v,0} (α:=Fin (Module.finrank ℂ V))).symm
  have h := basis_cost (q:=q) b ran hB bound
  apply Continuum.RankBound.mono h
  rw [Fintype.card_ulift,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

#print axioms observed

end Lattice.FiniteToll
