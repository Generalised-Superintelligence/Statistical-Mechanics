module

public import Lattice.LatticeFourier
public import Continuum.WeightExpansion

/-!
# Rank-one replacement inside a Hilbert-basis trace

The diagonal of a two-sided rank-one expansion is absolutely summable.
Parseval gives the cyclic scalar term, and absolute convergence permits
exchanging the basis and rank-expansion sums.
-/

@[expose] public section
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open ContinuousLinearMap InnerProductSpace
namespace Lattice.ColdTelescope

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I J : Type*} {c : I → ℂ} {x y : I → H}
variable (b : HilbertBasis J ℂ H)

omit [CompleteSpace H] in
theorem rank_square (hc : Summable (fun i => ‖c i‖)) {v : I → H}
    (hv : ∀ i, ‖v i‖ ≤ 1) (T : H →L[ℂ] H) :
    Summable (fun p : I × J => ‖c p.1‖ * ‖⟪T (v p.1),b p.2⟫_ℂ‖^2) := by
  have h i := (Continuum.HilbertRows.parseval b (T (v i))).mul_left ‖c i‖
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
    ⟨fun i => (h i).summable,?_⟩
  have g : Summable (fun i => ‖c i‖ * ‖T (v i)‖^2) := by
    refine (hc.mul_right (‖T‖^2)).of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun i => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hv i))) 2
  exact g.congr fun i => (h i).tsum_eq.symm

def rankEntry (c : I → ℂ) (x y : I → H) (L R : H →L[ℂ] H) (p : I × J) : ℂ :=
  c p.1 * (⟪y p.1,R (b p.2)⟫_ℂ * ⟪b p.2,L (x p.1)⟫_ℂ)

theorem rank_absolute (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (L R : H →L[ℂ] H) :
    Summable (rankEntry b c x y L R) := by
  refine ((rank_square b hc hy (adjoint R)).add (rank_square b hc hx L)).of_norm_bounded fun p => ?_
  simp only [rankEntry,norm_mul,adjoint_inner_left]
  rw [norm_inner_symm (b _),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith only [sq_nonneg (‖⟪y p.1,R (b p.2)⟫_ℂ‖-‖⟪L (x p.1),b p.2⟫_ℂ‖),
    sq_nonneg ‖⟪y p.1,R (b p.2)⟫_ℂ‖,sq_nonneg ‖⟪L (x p.1),b p.2⟫_ℂ‖]

theorem rank_row (L R : H →L[ℂ] H) (i : I) :
    HasSum (fun j => rankEntry b c x y L R (i,j)) (c i * ⟪y i,(R*L) (x i)⟫_ℂ) := by
  have h := (b.hasSum_inner_mul_inner (adjoint R (y i)) (L (x i))).mul_left (c i)
  simp only [adjoint_inner_left] at h
  exact h

omit [CompleteSpace H] in
theorem rank_column {A : H →L[ℂ] H}
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) A)
    (L R : H →L[ℂ] H) (j : J) :
    HasSum (fun i => rankEntry b c x y L R (i,j)) ⟪b j,L (A (R (b j)))⟫_ℂ := by
  have e := ((h.mapL (ContinuousLinearMap.apply ℂ H (R (b j)))).mapL L).mapL (innerSL ℂ (b j))
  refine e.congr_fun fun i => ?_
  simp only [rankEntry,innerSL_apply_apply,apply_apply,rankOne_apply,map_smul,smul_eq_mul]

/-- Trace of an arbitrary two-sided summable rank-one expansion. -/
theorem rank_sandwich {A : H →L[ℂ] H}
    (hc : Summable (fun i => ‖c i‖)) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) A) (L R : H →L[ℂ] H) :
    HasSum (fun j => ⟪b j,(L*A*R) (b j)⟫_ℂ) (∑' i, c i*⟪y i,(R*L) (x i)⟫_ℂ) := by
  have a := rank_absolute b hc hx hy L R
  have v := a.prod_symm.prod.hasSum
  have e : (∑' j, ∑' i, rankEntry b c x y L R (i,j)) = ∑' i, c i*⟪y i,(R*L) (x i)⟫_ℂ := by
    rw [Summable.tsum_comm (f := fun i j => rankEntry b c x y L R (i,j)) a]
    exact tsum_congr fun i => (rank_row b L R i).tsum_eq
  rw [← e]
  exact v.congr_fun fun j => (rank_column b h L R j).tsum_eq.symm

omit [CompleteSpace H] in
theorem rank_context_bound (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (W : H →L[ℂ] H) (i : I) : ‖c i*⟪y i,W (x i)⟫_ℂ‖ ≤ ‖c i‖*‖W‖ := by
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_inner_le_norm _ _).trans ?_
  have hw : ‖W (x i)‖ ≤ ‖W‖ := (W.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx i))
  exact (mul_le_of_le_one_left (norm_nonneg _) (hy i)).trans hw

omit [CompleteSpace H] in
theorem rank_context_summable (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (W : H →L[ℂ] H) :
    Summable (fun i => c i*⟪y i,W (x i)⟫_ℂ) :=
  (hc.mul_right ‖W‖).of_norm_bounded (rank_context_bound hx hy W)

omit [CompleteSpace H] in
theorem rank_context_tsum_bound (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (W : H →L[ℂ] H) (hw : ‖W‖ ≤ 1) :
    ‖∑' i, c i*⟪y i,W (x i)⟫_ℂ‖ ≤ ∑' i, ‖c i‖ := by
  have e (i : I) := (rank_context_bound (c := c) hx hy W i).trans
    (mul_le_of_le_one_right (norm_nonneg _) hw)
  have hs := hc.of_nonneg_of_le (fun i => norm_nonneg (c i*⟪y i,W (x i)⟫_ℂ)) e
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum e hc)

omit [CompleteSpace H] in
theorem rank_context_tsum_bound_of (hc : Summable (fun i => ‖c i‖))
    (W : H →L[ℂ] H) {ε : ℝ} (bound : ∀ i, ‖⟪y i,W (x i)⟫_ℂ‖ ≤ ε) :
    ‖∑' i, c i*⟪y i,W (x i)⟫_ℂ‖ ≤ ε*∑' i, ‖c i‖ := by
  have e (i : I) : ‖c i*⟪y i,W (x i)⟫_ℂ‖ ≤ ‖c i‖*ε := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound i) (norm_nonneg _)
  have hs := (hc.mul_right ε).of_nonneg_of_le (fun i => norm_nonneg (c i*⟪y i,W (x i)⟫_ℂ)) e
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum e (hc.mul_right ε)).trans_eq (by
    rw [tsum_mul_right,mul_comm]))

end Lattice.ColdTelescope
