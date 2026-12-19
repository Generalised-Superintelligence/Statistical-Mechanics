module

public import Lattice.ColdSpectralPowers
public import Lattice.ColdTelescope

@[expose] public section

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open Continuum.CutTrace (Represents)

namespace Lattice.ColdSpectral

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type v} {c : I → ℂ} {x y : I → H}

private def rankTerm (c : I → ℂ) (x y : I → H) (i : I) :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  c i • ((innerSL ℂ (y i)).comp (ContinuousLinearMap.apply ℂ H (x i)))

omit [CompleteSpace H] in
private theorem rankTerm_bound (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (i : I) : ‖rankTerm c x y i‖ ≤ ‖c i‖ := by
  apply opNorm_le_bound _ (norm_nonneg _) _
  intro T
  exact ColdTelescope.rank_context_bound (c := c) hx hy T i

set_option maxHeartbeats 1000000 in
/-- Every norm-summable unit-vector rank-one expansion has a trace weight
in any Hilbert basis. -/
theorem traceClass_of_rank {A : H →L[ℂ] H} (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) A) : TraceClass A := by
  let F := ∑' i, rankTerm c x y i
  have hs : Summable (rankTerm c x y) :=
    Summable.of_norm_bounded (f := rankTerm c x y) hc
      (fun i => rankTerm_bound (c := c) hx hy i)
  refine ⟨F,?_⟩
  intro J b L R
  have value (T : H →L[ℂ] H) :
      F T = ∑' i, c i * ⟪y i,T (x i)⟫_ℂ := by
    have e := hs.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ T)
    exact (e.congr_fun (fun i => by rfl)).tsum_eq.symm
  rw [value]
  exact ColdTelescope.rank_sandwich b hc hx hy h L R

omit [CompleteSpace H] in
theorem traceClass_add {A B : H →L[ℂ] H} (hA : TraceClass A) (hB : TraceClass B) :
    TraceClass (A+B) := by
  obtain ⟨F,hF⟩ := hA
  obtain ⟨G,hG⟩ := hB
  exact ⟨F+G,Continuum.TraceWeight.add hF hG⟩

omit [CompleteSpace H] in
theorem traceClass_sub {A B : H →L[ℂ] H} (hA : TraceClass A) (hB : TraceClass B) :
    TraceClass (A-B) := by
  obtain ⟨F,hF⟩ := hA
  obtain ⟨G,hG⟩ := hB
  refine ⟨F-G,?_⟩
  intro J b L R
  simpa only [sub_apply,map_sub,inner_sub_right] using (hF b L R).sub (hG b L R)

omit [CompleteSpace H] in
theorem traceClass_of_difference {A B : H →L[ℂ] H} (hB : TraceClass B)
    (hD : TraceClass (A-B)) : TraceClass A := by
  rw [← sub_add_cancel A B]
  exact traceClass_add hD hB

/-- The trace-class hypothesis on a full cut is preserved under the
same finite or summable rank-one replacements used in the telescope. -/
theorem traceClass_of_rank_difference {A B : H →L[ℂ] H} (hB : TraceClass B)
    (hc : Summable (fun i => ‖c i‖))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : HasSum (fun i => c i • rankOne ℂ (x i) (y i)) (A-B)) :
    TraceClass A :=
  traceClass_of_difference hB (traceClass_of_rank hc hx hy h)

/-- Any finite frame has a trace weight, including vectors of arbitrary
norm. -/
theorem traceClass_finite_frame {ι : Type v} [Fintype ι] (w : ι → H) :
    TraceClass (∑ i, rankOne ℂ (w i) (w i)) := by
  let r (i : ι) : ℝ := ‖w i‖+1
  have hr (i : ι) : 0 < r i := by dsimp [r]; positivity
  let z (i : ι) : H := ((r i : ℂ)⁻¹) • w i
  let c (i : ι) : ℂ := (r i:ℂ)^2
  have nz (i : ι) : ‖z i‖ ≤ 1 := by
    dsimp [z]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr i),
      inv_mul_eq_div]
    exact (div_le_one (hr i)).mpr (by dsimp [r]; linarith)
  have eq (i : ι) : c i • rankOne ℂ (z i) (z i) = rankOne ℂ (w i) (w i) := by
    ext v : 1
    simp only [c,z,smul_apply,rankOne_apply,inner_smul_left,smul_smul,map_inv₀,Complex.conj_ofReal]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr (hr i).ne']
  have h : HasSum (fun i => c i • rankOne ℂ (z i) (z i)) (∑ i, rankOne ℂ (w i) (w i)) := by
    simpa only [eq] using (hasSum_fintype (fun i => rankOne ℂ (w i) (w i)))
  exact traceClass_of_rank Summable.of_finite nz nz h

#print axioms traceClass_of_rank
#print axioms traceClass_finite_frame

end Lattice.ColdSpectral
