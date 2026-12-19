module

public import Continuum.RenyiTrace

/-!
# Positive trace-class operators given by square-summable vectors
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
namespace Continuum.GramSeries

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι : Type*} {v : ι → H}

def mass (v : ι → H) (i : ι) := ‖v i‖^2
def op (v : ι → H) := ∑' i, rankOne ℂ (v i) (v i)
def quad (A : H →L[ℂ] H) (x : H) := (⟪x,A x⟫_ℂ).re

omit [CompleteSpace H] in
theorem rank (x y : H) : IsCompactOperator (rankOne ℂ x y) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp (toSpanSingleton ℂ x)

omit [CompleteSpace H] in
theorem rank_sum (v : ι → H) (s : Finset ι) :
    IsCompactOperator (∑ i ∈ s, rankOne ℂ (v i) (v i) : H →L[ℂ] H) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s h ih => rw [Finset.sum_insert h]; exact (rank ..).add ih

variable (p : Summable (mass v))
include p

theorem converges : HasSum (fun i => rankOne ℂ (v i) (v i)) (op v) := by
  refine (p.of_norm_bounded fun i => ?_).hasSum
  rw [norm_rankOne,mass,sq]

theorem compact : IsCompactOperator (op v) :=
  isCompactOperator_of_tendsto (converges p) (Eventually.of_forall (rank_sum v))

theorem action (x : H) :
    HasSum (fun i => ⟪v i,x⟫_ℂ • v i) (op v x) :=
  (converges p).mapL (ContinuousLinearMap.apply ℂ H x)

theorem form (x : H) :
    HasSum (fun i => ‖⟪v i,x⟫_ℂ‖^2) (quad (op v) x) := by
  have h := ((action p x).mapL (innerSL ℂ x)).mapL Complex.reCLM
  refine h.congr_fun fun i => ?_
  simp only [innerSL_apply_apply,inner_smul_right,← inner_conj_symm x (v i),
    RCLike.mul_conj,← RCLike.ofReal_pow]
  rfl

theorem positive (x : H) : 0 ≤ quad (op v) x :=
  HasSum.nonneg (fun _ => sq_nonneg _) (form p x)

theorem symmetric : (op v).IsSymmetric := by
  intro x y
  have a := ((action p x).mapL (innerSL ℂ y)).star
  change ⟪op v x,y⟫_ℂ = ⟪x,op v y⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (op v x) y]
  refine a.unique (((action p y).mapL (innerSL ℂ x)).congr_fun fun i => ?_)
  simp only [innerSL_apply_apply,inner_smul_right,← starRingEnd_apply,map_mul,inner_conj_symm]
  ring

theorem trace {κ : Type*} (b : HilbertBasis κ ℂ H) :
    HasSum (fun j => quad (op v) (b j)) (∑' i, mass v i) := by
  let r : ι × κ → ℝ := fun x => ‖⟪v x.1,b x.2⟫_ℂ‖^2
  have h (i : ι) : HasSum (fun j => r (i,j)) (mass v i) := HilbertRows.parseval b (v i)
  have t : Summable r := (summable_prod_of_nonneg (show 0 ≤ r from fun _ => sq_nonneg _)).mpr
    ⟨fun i => (h i).summable,p.congr fun i => (h i).tsum_eq.symm⟩
  have u : (∑' j, ∑' i, r (i,j)) = ∑' i, mass v i := by
    rw [Summable.tsum_comm (f := fun i j => r (i,j)) t]
    exact tsum_congr fun i => (h i).tsum_eq
  rw [← u]
  exact t.prod_symm.prod.hasSum.congr_fun fun j => (form p (b j)).tsum_eq.symm

end Continuum.GramSeries
