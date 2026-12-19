module

public import Lattice.WarmTraceDiagonal

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)

namespace Lattice.WarmTrace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : ℕ → Op H} {M : ℕ → ℝ} {F : ℕ → Weight H} {B : Op H}

/-- A countable family of operators with unit rank costs admits a
family of trace weights satisfying the same individual bounds. -/
theorem weights_of_cost (h : ∀ n, Cost (A n) 1 (M n)) :
    ∃ F : ℕ → Weight H, (∀ n, Represents (A n) (F n)) ∧ ∀ n, ‖F n‖ ≤ M n := by
  choose F hF hbound using fun n => weight_of_cost (h n)
  exact ⟨F,hF,hbound⟩

theorem weights_summable (h : ∀ n, Cost (A n) 1 (M n)) (hm : Summable M)
    (rep : ∀ n, Represents (A n) (F n)) :
    Summable (fun n => ‖F n‖) :=
  hm.of_nonneg_of_le (fun n => norm_nonneg (F n)) (fun n => weight_bound_of_cost (h n) (rep n))

omit [CompleteSpace H] in
/-- Evaluation of the norm-summable family of trace weights commutes
with its series. -/
theorem weight_sum_apply (hs : Summable (fun n => ‖F n‖)) (T : Op H) :
    HasSum (fun n => F n T) ((∑' n,F n) T) := by
  have hF : Summable F := Summable.of_norm (f := F) hs
  exact hF.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ T)

set_option maxHeartbeats 1000000 in
/-- Trace weights are closed under countable series when the individual
unit rank costs have summable bounds. This proves absolute convergence
of the double basis diagonal series before exchanging its sums. -/
theorem represents_sum (h : ∀ n, Cost (A n) 1 (M n)) (hm : Summable M)
    (hAB : HasSum A B) (rep : ∀ n, Represents (A n) (F n)) :
    Represents B (∑' n,F n) := by
  have hw := weights_summable h hm rep
  intro J b L R
  let e (p : ℕ × J) := ⟪b p.2,L (A p.1 (R (b p.2)))⟫_ℂ
  have hnorm : Summable (fun p => ‖e p‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun n => (diagonal_cost_bound b (h n) L R).1,?_⟩
    exact (hm.mul_right (‖L‖^2+‖R‖^2)).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      (fun n => (diagonal_cost_bound b (h n) L R).2)
  have he : Summable e := hnorm.of_norm
  have hcolumn (j : J) : HasSum (fun n => e (n,j))
      ⟪b j,L (B (R (b j)))⟫_ℂ := by
    have q := ((hAB.mapL (ContinuousLinearMap.apply ℂ H (R (b j)))).mapL L).mapL
      (innerSL ℂ (b j))
    simpa only [e,apply_apply,innerSL_apply_apply] using q
  have eq : (∑' j, ∑' n, e (n,j)) = (∑' n,F n) (R*L) := by
    rw [Summable.tsum_comm (f := fun n j => e (n,j)) he,
      ← (weight_sum_apply hw (R*L)).tsum_eq]
    exact tsum_congr fun n => (rep n b L R).tsum_eq
  rw [← eq]
  exact he.prod_symm.prod.hasSum.congr_fun fun j => (hcolumn j).tsum_eq.symm

/-- The full stability statement: the trace weight series represents
the operator series, is absolutely summable, and commutes with
evaluation on every bounded test operator. -/
theorem series (h : ∀ n, Cost (A n) 1 (M n)) (hm : Summable M)
    (hAB : HasSum A B) (rep : ∀ n, Represents (A n) (F n)) :
    Represents B (∑' n,F n) ∧ Summable (fun n => ‖F n‖) ∧
      ∀ T : Op H, HasSum (fun n => F n T) ((∑' n,F n) T) := by
  have hw := weights_summable h hm rep
  exact ⟨represents_sum h hm hAB rep,hw,weight_sum_apply hw⟩

set_option maxHeartbeats 1000000 in
/-- In particular the total trace weight has norm at most the sum of
the individual rank-cost bounds. -/
theorem sum_weight_bound (h : ∀ n, Cost (A n) 1 (M n)) (hm : Summable M)
    (rep : ∀ n, Represents (A n) (F n)) :
    ‖∑' n,F n‖ ≤ ∑' n,M n := by
  have hF : Summable (fun n => ‖F n‖) := weights_summable h hm rep
  have h₁ : ‖∑' n,F n‖ ≤ ∑' n,‖F n‖ := norm_tsum_le_tsum_norm (f := F) hF
  have h₂ : (∑' n, ‖F n‖) ≤ ∑' n,M n :=
    hF.tsum_le_tsum (fun n => weight_bound_of_cost (h n) (rep n)) hm
  exact h₁.trans h₂

#print axioms weights_of_cost
#print axioms series
#print axioms sum_weight_bound

end Lattice.WarmTrace
