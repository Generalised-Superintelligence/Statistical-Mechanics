module

public import Lattice.WarmCut
public import Lattice.ColdRank

/-!
# Rank cost of deleting the off-diagonal blocks

Each rectangular block factors through the restriction to a finite
set of sites. Its rank-one expansion has cost at most the cardinality
of that set, with no dependence on the ambient Hilbert space.
-/

@[expose] public section
noncomputable section
open Set InnerProductSpace ContinuousLinearMap
open scoped Classical lp InnerProductSpace
open Continuum.RankBound (Cost)
namespace Lattice.WarmCut

open Lattice.SiteMask

universe u
variable {G : Type u}

def cutPoint (i : G) : Space G := lp.single 2 i (1:ℂ)

theorem cutPoint_norm (i : G) : ‖cutPoint i‖ = 1 := by simp [cutPoint,lp.norm_single]

theorem cutPoint_inner (i : G) (x : Space G) : ⟪cutPoint i,x⟫_ℂ = x i := by
  rw [cutPoint,lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem single_smul_cutPoint (i : G) (c : ℂ) : lp.single 2 i c = c • cutPoint i := by
  ext j
  simp only [cutPoint,lp.coeFn_smul,Pi.smul_apply,lp.single_apply,Pi.single_apply]
  by_cases h : j=i <;> simp [h]

theorem mask_rank_sum (E : Finset G) : mask (E : Set G) = ∑ i : E, rankOne ℂ (cutPoint i.1) (cutPoint i.1) := by
  ext x : 1
  rw [sum_apply,mask_finset_sum,← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl; intro i _
  rw [rankOne_apply,cutPoint_inner,single_smul_cutPoint]

theorem mask_cost (E : Finset G) : Cost (mask (E : Set G)) 1 E.card := by
  have h := Lattice.ColdRank.rank_cost (q := 1) (fun _ : E => (1:ℂ))
    (fun i : E => cutPoint i.1) (fun i : E => cutPoint i.1)
    (fun i => (cutPoint_norm i.1).le) (fun i => (cutPoint_norm i.1).le) zero_lt_one le_rfl
    (hasSum_fintype (fun _ : E => ‖(1:ℂ)‖ ^ (1:ℝ))).summable
  simpa only [tsum_fintype,one_smul,norm_one,Real.one_rpow,Finset.sum_const,Fintype.card_coe,
    Finset.card_univ,nsmul_eq_mul,mul_one,← mask_rank_sum] using h

theorem mul_contraction {A B : Operator G} (hA : ‖A‖≤1) (hB : ‖B‖≤1) : ‖A*B‖≤1 :=
  (norm_mul_le _ _).trans (by simpa only [one_mul] using mul_le_mul hA hB (norm_nonneg _) zero_le_one)

theorem corner_left_cost (E : Finset G) (X : Operator G) (hX : ‖X‖≤1) :
    Cost (mask (E : Set G)*X*mask (E : Set G)ᶜ) 1 E.card := by
  have hB := mul_contraction hX (norm_mask_le (E : Set G)ᶜ)
  have hT : ‖adjoint (X*mask (E : Set G)ᶜ)‖≤1 := by
    simpa only [adjoint.norm_map] using hB
  have h := Continuum.RankBound.sandwich (mask_cost E) (1 : Operator G)
    (adjoint (X*mask (E : Set G)ᶜ)) norm_id_le hT
  change Cost (1 * mask (E : Set G) * adjoint (adjoint (X*mask (E : Set G)ᶜ))) 1 E.card at h
  simpa only [adjoint_adjoint,one_mul,mul_assoc] using h

theorem corner_right_cost (E : Finset G) (X : Operator G) (hX : ‖X‖≤1) :
    Cost (mask (E : Set G)ᶜ*X*mask (E : Set G)) 1 E.card := by
  have hB := mul_contraction (norm_mask_le (E : Set G)ᶜ) hX
  have h := Continuum.RankBound.sandwich (mask_cost E) (mask (E : Set G)ᶜ*X)
    (1 : Operator G) hB norm_id_le
  change Cost ((mask (E : Set G)ᶜ*X) * mask (E : Set G) * adjoint (1 : Operator G)) 1 E.card at h
  simpa only [adjoint_one,mul_one] using h

theorem split_cost (E : Finset G) (X : Operator G) (hX : ‖X‖≤1) :
    Cost (splitAt E X-X) 1 (2*E.card) := by
  rw [split_difference]
  have hL : Cost (-(mask (E : Set G)*X*mask (E : Set G)ᶜ)) 1 E.card := by
    simpa only [norm_neg,norm_one,Real.one_rpow,one_mul,neg_one_smul] using
      Continuum.RankBound.scale (corner_left_cost E X hX) (-1:ℂ)
  have h := Continuum.RankBound.sub hL (corner_right_cost E X hX)
  exact Continuum.RankBound.mono h (by ring_nf; norm_cast)

end Lattice.WarmCut
