module

public import Lattice.WarmSplitJensenCore

@[expose] public section
noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped Classical BigOperators
open Lattice.Symbol Lattice.WarmJensen
namespace Lattice.WarmSplitJensen

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def triple (ha : Occupation a) (E U : Finset (d → ℤ)) (f : ℝ → ℝ) : ℝ :=
  SiteTrace.trace ha f E + SiteTrace.trace ha f (U \ E) - SiteTrace.trace ha f U

theorem triple_sub (ha : Occupation a) (E U : Finset (d → ℤ)) (f g : ℝ → ℝ) :
    triple ha E U (fun x => f x-g x) = triple ha E U f-triple ha E U g := by
  unfold triple
  simp only [SiteTrace.trace_sub]
  ring

def rowDifference (ha : Occupation a) (S U : Finset (d → ℤ)) (i : S) (f : ℝ → ℝ) : ℝ :=
  f (level ha S i) - ∑ j : U, f (level ha U j) * weight ha S U i j

def rowGap (ha : Occupation a) (S U : Finset (d → ℤ)) (i : S) : ℝ :=
  ∑ j : U, (level ha U j-level ha S i)^2 * weight ha S U i j

theorem row_gap_nonneg (ha : Occupation a) (S U : Finset (d → ℤ)) (i : S) :
    0 ≤ rowGap ha S U i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (weight_nonneg ha S U i j))

theorem row_gap_eq (ha : Occupation a) {S U : Finset (d → ℤ)} (h : S ⊆ U) (i : S) :
    rowGap ha S U i =
      (∑ j : U, (level ha U j)^2 * weight ha S U i j) - (level ha S i)^2 := by
  let μ := level ha S i
  let lam (j : U) := level ha U j
  let w (j : U) := weight ha S U i j
  have e (j : U) : (lam j-μ)^2*w j = (lam j)^2*w j - (2*μ)*(lam j*w j) + μ^2*w j := by ring
  have hw : ∑ j : U, w j = 1 := row_weight_sum ha h i
  have hm : ∑ j : U, lam j*w j = μ := row_weight_mean ha h i
  unfold rowGap
  change (∑ j : U, (lam j-μ)^2*w j) = _
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
    ← Finset.mul_sum, hw]
  dsimp [μ,lam,w]
  ring

theorem row_variance_eq (ha : Occupation a) {S U : Finset (d → ℤ)} (h : S ⊆ U) (i : S) :
    rowDifference ha S U i LayerTransfer.variance = rowGap ha S U i := by
  let μ := level ha S i
  let lam (j : U) := level ha U j
  let w (j : U) := weight ha S U i j
  have e (x : ℝ) : LayerTransfer.variance x = x-x^2 := by unfold LayerTransfer.variance; ring
  have hm : ∑ j : U, lam j*w j = μ := row_weight_mean ha h i
  rw [row_gap_eq ha h]
  unfold rowDifference
  change LayerTransfer.variance μ - (∑ j : U, LayerTransfer.variance (lam j)*w j) = _
  simp_rw [e, sub_mul, Finset.sum_sub_distrib]
  rw [hm]
  dsimp [μ,lam,w]
  ring

theorem row_bound (ha : Occupation a) {S U : Finset (d → ℤ)} (h : S ⊆ U) (i : S)
    {f df : ℝ → ℝ} {u v ε : ℝ} (hr : ∀ x, a x ∈ Icc u v)
    (ht : WarmJensen.TaylorBound f df u v ε) :
    |rowDifference ha S U i f| ≤ ε * rowGap ha S U i := by
  let μ := level ha S i
  let lam (j : U) := level ha U j
  let w (j : U) := weight ha S U i j
  let R (j : U) := (f (lam j)-f μ-df μ*(lam j-μ))*w j
  have hw : ∑ j : U, w j = 1 := row_weight_sum ha h i
  have hm : ∑ j : U, lam j*w j = μ := row_weight_mean ha h i
  have e (j : U) : R j = f (lam j)*w j - f μ*w j - df μ*(lam j*w j) + (df μ*μ)*w j := by
    unfold R
    ring
  have hR : (∑ j : U, R j) = - rowDifference ha S U i f := by
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hw, hm]
    unfold rowDifference
    dsimp [μ,lam,w]
    ring
  have hp (j : U) : |R j| ≤ ε * ((lam j-μ)^2*w j) := by
    have hz : 0 ≤ w j := weight_nonneg ha S U i j
    unfold R
    rw [abs_mul, abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_right
      (ht μ (level_mem ha S i hr) (lam j) (level_mem ha U j hr)) hz).trans_eq (by ring)
  calc
    _ = |∑ j : U, R j| := by rw [hR, abs_neg]
    _ ≤ ∑ j : U, |R j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : U, ε * ((lam j-μ)^2*w j) := Finset.sum_le_sum (fun j _ => hp j)
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem column_trace (ha : Occupation a) (E U : Finset (d → ℤ)) (h : E ⊆ U) (f : ℝ → ℝ) :
    (∑ i : E, ∑ j : U, f (level ha U j)*weight ha E U i j) +
      (∑ i : (U \ E : Finset (d → ℤ)), ∑ j : U, f (level ha U j)*weight ha (U \ E) U i j) =
      SiteTrace.trace ha f U := by
  rw [show (∑ i : E, ∑ j : U, f (level ha U j)*weight ha E U i j) =
      ∑ j : U, ∑ i : E, f (level ha U j)*weight ha E U i j from Finset.sum_comm,
    show (∑ i : (U \ E : Finset (d → ℤ)), ∑ j : U, f (level ha U j)*weight ha (U \ E) U i j) =
      ∑ j : U, ∑ i : (U \ E : Finset (d → ℤ)), f (level ha U j)*weight ha (U \ E) U i j
      from Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  unfold SiteTrace.trace
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add, split_column_weight_sum ha E U h, mul_one]
  rfl

theorem triple_rows (ha : Occupation a) (E U : Finset (d → ℤ)) (h : E ⊆ U) (f : ℝ → ℝ) :
    triple ha E U f =
      (∑ i : E, rowDifference ha E U i f) +
        (∑ i : (U \ E : Finset (d → ℤ)), rowDifference ha (U \ E) U i f) := by
  unfold triple rowDifference
  simp_rw [Finset.sum_sub_distrib]
  rw [← column_trace ha E U h f]
  unfold SiteTrace.trace
  change (∑ i : E, f (level ha E i)) +
    (∑ i : (U \ E : Finset (d → ℤ)), f (level ha (U \ E) i)) - _ = _
  ring

theorem triple_variance (ha : Occupation a) (E U : Finset (d → ℤ)) (h : E ⊆ U) :
    triple ha E U LayerTransfer.variance =
      (∑ i : E, rowGap ha E U i) +
        (∑ i : (U \ E : Finset (d → ℤ)), rowGap ha (U \ E) U i) := by
  rw [triple_rows ha E U h]
  simp_rw [row_variance_eq ha h, row_variance_eq ha Finset.sdiff_subset]

theorem variance_nonneg (ha : Occupation a) (E U : Finset (d → ℤ)) (h : E ⊆ U) :
    0 ≤ triple ha E U LayerTransfer.variance := by
  rw [triple_variance ha E U h]
  exact add_nonneg (Finset.sum_nonneg (fun i _ => row_gap_nonneg ha E U i))
    (Finset.sum_nonneg (fun i _ => row_gap_nonneg ha (U \ E) U i))

/-- Finite split Jensen inequality. The affine Taylor term cancels by
the diagonal identity, and the exact quadratic error is split variance. -/
theorem bound (ha : Occupation a) (E U : Finset (d → ℤ)) (hEU : E ⊆ U)
    {g dg : ℝ → ℝ} {u v ε : ℝ} (hr : ∀ t, a t ∈ Icc u v)
    (ht : WarmJensen.TaylorBound g dg u v ε) :
    |triple ha E U g| ≤ ε * triple ha E U LayerTransfer.variance := by
  rw [triple_rows ha E U hEU, triple_variance ha E U hEU]
  calc
    _ ≤ |∑ i : E, rowDifference ha E U i g| +
        |∑ i : (U \ E : Finset (d → ℤ)), rowDifference ha (U \ E) U i g| := abs_add_le _ _
    _ ≤ (∑ i : E, |rowDifference ha E U i g|) +
        (∑ i : (U \ E : Finset (d → ℤ)), |rowDifference ha (U \ E) U i g|) :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ i : E, ε * rowGap ha E U i) +
        (∑ i : (U \ E : Finset (d → ℤ)), ε * rowGap ha (U \ E) U i) :=
      add_le_add (Finset.sum_le_sum (fun i _ => row_bound ha hEU i hr ht))
        (Finset.sum_le_sum (fun i _ => row_bound ha Finset.sdiff_subset i hr ht))
    _ = _ := by simp only [← Finset.mul_sum, mul_add]

end Lattice.WarmSplitJensen
