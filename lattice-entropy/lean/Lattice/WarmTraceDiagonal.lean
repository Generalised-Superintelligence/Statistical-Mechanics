module

public import Lattice.WarmTraceRank

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)

namespace Lattice.WarmTrace

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type v} {J : Type w} {c : I → ℂ} {x y : I → H}
variable (b : HilbertBasis J ℂ H)

omit [CompleteSpace H] in
private theorem rank_square_bound (hc : Summable (fun i => ‖c i‖)) {v : I → H}
    (hv : ∀ i, ‖v i‖ ≤ 1) (T : Op H) :
    (∑' p : I × J, ‖c p.1‖ * ‖⟪T (v p.1),b p.2⟫_ℂ‖^2) ≤
      (∑' i, ‖c i‖) * ‖T‖^2 := by
  have hs := ColdTelescope.rank_square b hc hv T
  rw [hs.tsum_prod,← tsum_mul_right]
  apply hs.prod.tsum_le_tsum _ (hc.mul_right (‖T‖^2))
  intro i
  have h := (Continuum.HilbertRows.parseval b (T (v i))).mul_left ‖c i‖
  rw [h.tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hv i))) _

/-- Absolute diagonal sums of sandwiched rank-one expansions admit a
uniform bound in terms of their total coefficient mass and the norms
of the sandwich operators. -/
theorem diagonal_rank_bound {D : Op H} (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hD : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) D) (L R : Op H) :
    Summable (fun j => ‖⟪b j,L (D (R (b j)))⟫_ℂ‖) ∧
    (∑' j, ‖⟪b j,L (D (R (b j)))⟫_ℂ‖) ≤
      (∑' i, ‖c i‖)*(‖L‖^2+‖R‖^2) := by
  let e := ColdTelescope.rankEntry b c x y L R
  have hs : Summable (fun p => ‖e p‖) := (ColdTelescope.rank_absolute b hc hx hy L R).norm
  have hpoint (j : J) : ‖⟪b j,L (D (R (b j)))⟫_ℂ‖ ≤ ∑' i, ‖e (i,j)‖ := by
    rw [← (ColdTelescope.rank_column b hD L R j).tsum_eq]
    exact norm_tsum_le_tsum_norm (hs.prod_symm.prod_factor j)
  have hd := hs.prod_symm.prod.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hd,?_⟩
  have hr := ColdTelescope.rank_square b hc hy (adjoint R)
  have hl := ColdTelescope.rank_square b hc hx L
  have hmajor (p : I × J) : ‖e p‖ ≤
      ‖c p.1‖ * ‖⟪adjoint R (y p.1), b p.2⟫_ℂ‖^2 +
      ‖c p.1‖ * ‖⟪L (x p.1), b p.2⟫_ℂ‖^2 := by
    simp only [e,ColdTelescope.rankEntry,norm_mul,adjoint_inner_left]
    rw [norm_inner_symm (b _),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith only [sq_nonneg (‖⟪y p.1,R (b p.2)⟫_ℂ‖-‖⟪L (x p.1),b p.2⟫_ℂ‖),
      sq_nonneg ‖⟪y p.1,R (b p.2)⟫_ℂ‖,sq_nonneg ‖⟪L (x p.1),b p.2⟫_ℂ‖]
  calc
    _ ≤ ∑' j, ∑' i, ‖e (i,j)‖ := hd.tsum_le_tsum hpoint hs.prod_symm.prod
    _ = ∑' p, ‖e p‖ := by
      rw [Summable.tsum_comm (f := fun i j => ‖e (i,j)‖) hs,← hs.tsum_prod]
    _ ≤ _ := by
      refine (hs.tsum_le_tsum hmajor (hr.add hl)).trans ?_
      rw [Summable.tsum_add hr hl, mul_add]
      have br := rank_square_bound b hc hy (adjoint R)
      have bl := rank_square_bound b hc hx L
      rw [adjoint.norm_map R] at br
      linarith only [br,bl]

/-- Unit rank cost gives the same absolute diagonal estimate directly,
uniformly in the chosen Hilbert basis. -/
theorem diagonal_cost_bound {D : Op H} {M : ℝ} (h : Cost D 1 M)
    (L R : Op H) :
    Summable (fun j => ‖⟪b j,L (D (R (b j)))⟫_ℂ‖) ∧
    (∑' j, ‖⟪b j,L (D (R (b j)))⟫_ℂ‖) ≤ M*(‖L‖^2+‖R‖^2) := by
  obtain ⟨ι,w,x,y,r,_,hM⟩ := h
  have hc : Summable (fun i => ‖(w i:ℂ)‖) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r.pos _)] using r.finite
  obtain ⟨ha,bd⟩ := diagonal_rank_bound b hc r.left r.right r.expansion L R
  have hm : (∑' i, ‖(w i:ℂ)‖) ≤ M := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r.pos _),Real.rpow_one] using hM
  exact ⟨ha,bd.trans (mul_le_mul_of_nonneg_right hm (by positivity))⟩

#print axioms diagonal_cost_bound

end Lattice.WarmTrace
