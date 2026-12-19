module

public import Lattice.ColdSpectralRank
public import Continuum.RankBound

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory Set ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)

namespace Lattice.WarmTrace

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
abbrev Weight (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := Op H →L[ℂ] ℂ

variable {I : Type v} {c : I → ℂ} {x y : I → H}
variable {D : Op H} {F : Weight H}

theorem rank_trace_value (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hD : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) D)
    (hF : Represents D F) (T : Op H) :
    F T = ∑' i, c i*⟪y i,T (x i)⟫_ℂ := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ H
  have h₁ := hF b 1 T
  have h₂ := ColdTelescope.rank_sandwich b hc hx hy hD 1 T
  simp only [mul_one,one_mul] at h₁ h₂
  exact h₁.unique h₂

/-- The operator norm of the trace weight is at most the total mass of
the absolute rank-one coefficients. -/
theorem rank_weight_bound (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hD : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) D)
    (hF : Represents D F) :
    ‖F‖ ≤ ∑' i, ‖c i‖ := by
  apply opNorm_le_bound _ (tsum_nonneg (fun _ => norm_nonneg _))
  intro T
  rw [rank_trace_value hc hx hy hD hF T]
  have hbound := ColdTelescope.rank_context_bound (c := c) hx hy T
  have hs := (hc.mul_right ‖T‖).of_nonneg_of_le (fun i => norm_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hbound (hc.mul_right ‖T‖)).trans_eq (tsum_mul_right))

/-- Unit rank cost supplies a trace weight with the stated cost as its
operator norm bound. -/
theorem weight_of_cost {M : ℝ} (h : Cost D 1 M) :
    ∃ F : Weight H, Represents D F ∧ ‖F‖ ≤ M := by
  obtain ⟨ι,w,x,y,r,hs,hM⟩ := h
  have hc : Summable (fun i => ‖(w i:ℂ)‖) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r.pos _)] using r.finite
  obtain ⟨F,hF⟩ := ColdSpectral.traceClass_of_rank hc r.left r.right r.expansion
  refine ⟨F,hF,(rank_weight_bound hc r.left r.right r.expansion hF).trans ?_⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r.pos _),Real.rpow_one] using hM

theorem weight_bound_of_cost {M : ℝ} (h : Cost D 1 M) (hF : Represents D F) : ‖F‖ ≤ M := by
  obtain ⟨G,hG,hM⟩ := weight_of_cost h
  rw [Continuum.TraceWeight.unique hF hG]
  exact hM

/-- A fixed trace-class weight is continuous on uniformly bounded
strongly convergent families of test operators. -/
theorem strong_continuity {M : ℝ} (h : Cost D 1 M) (hF : Represents D F)
    {α : Type*} {l : Filter α} {T : α → Op H} {T₀ : Op H}
    {C : ℝ} (hC : ∀ n, ‖T n‖ ≤ C)
    (strong : ∀ z : H, Tendsto (fun n => T n z) l (𝓝 (T₀ z))) :
    Tendsto (fun n => F (T n)) l (𝓝 (F T₀)) := by
  obtain ⟨ι,w,x,y,r,_,_⟩ := h
  have hc : Summable (fun i => ‖(w i:ℂ)‖) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r.pos _)] using r.finite
  simp_rw [rank_trace_value hc r.left r.right r.expansion hF]
  apply tendsto_tsum_of_dominated_convergence (hc.mul_right C) _
    (Eventually.of_forall fun n i =>
      (ColdTelescope.rank_context_bound (c := fun i => (w i:ℂ)) r.left r.right (T n) i).trans
        (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)))
  intro i
  exact (((innerSL ℂ (y i)).continuous.tendsto (T₀ (x i))).comp
    (strong (x i))).const_mul (w i:ℂ)

#print axioms weight_of_cost
#print axioms strong_continuity

end Lattice.WarmTrace
