module

public import Continuum.Diagonalization
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Finite-dimensional approximations of an operator

It suffices to make the operator small on vectors orthogonal to a
finite list. The dimension of the span controls the number of large
singular values. No ordering of the spectrum is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap Module.End Submodule
namespace Continuum.FiniteTail

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Type v} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : H →L[ℂ] G} {N d : ℕ} {ε : ℝ}

def Estimate (A : H →L[ℂ] G) (N : ℕ) (ε : ℝ) : Prop :=
  ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ N ∧
    ∀ x ∈ Vᗮ, ‖A x‖ ≤ ε * ‖x‖

def Rapid (A : H →L[ℂ] G) (d : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Estimate A (d^n) (C*r^n)

theorem by_vectors {ι : Type*} [Fintype ι] (b : ι → H) (m : Fintype.card ι ≤ N)
    (h : ∀ x : H, (∀ i, ⟪b i,x⟫_ℂ = 0) → ‖A x‖ ≤ ε * ‖x‖) : Estimate A N ε := by
  refine ⟨span ℂ (Set.range b),FiniteDimensional.span_of_finite ℂ (Set.finite_range b),
    ?_,fun x p => h x fun i => ?_⟩
  · exact (finrank_range_le_card (R := ℂ) b).trans m
  exact inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) p

theorem approximation (h : Estimate A N ε) (p : 0 ≤ ε) :
    ∃ B : H →L[ℂ] G, IsCompactOperator B ∧ ‖A-B‖ ≤ ε := by
  obtain ⟨V,i,_,e⟩ := h
  let B := A.comp V.starProjection
  refine ⟨B,?_,ContinuousLinearMap.opNorm_le_bound _ p fun x => ?_⟩
  · exact (isCompactOperator_of_locallyCompactSpace_dom V.orthogonalProjectionOnto).clm_comp
      (A.comp V.subtypeL)
  · have l : ‖x - V.starProjection x‖ ≤ ‖x‖ := by
      rw [← V.starProjection_orthogonal_val]
      exact Vᗮ.norm_starProjection_apply_le _
    rw [sub_apply,show B x = A (V.starProjection x) from rfl,← map_sub]
    exact (e _ (V.sub_starProjection_mem_orthogonal x)).trans (mul_le_mul_of_nonneg_left l p)

theorem compact [CompleteSpace G] (h : Rapid A d) : IsCompactOperator A := by
  obtain ⟨C,c,k⟩ := h (1/2) (by norm_num) (by norm_num)
  choose B u w using fun n => approximation (k n) (by positivity)
  apply isCompactOperator_of_tendsto (F := B) (l := atTop) _ (Eventually.of_forall u)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num)).const_mul C
  rw [mul_zero] at t
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact w n) t

end Continuum.FiniteTail
