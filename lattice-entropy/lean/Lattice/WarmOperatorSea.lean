module

public import Lattice.WarmOperatorSeaSpectrum

/-! Finite-rank relative entropy for a pure lattice sea, directly in
the infinite Hilbert space. -/

@[expose] public section
noncomputable section

open Set ContinuousLinearMap InnerProductSpace Polynomial
open scoped Classical InnerProductSpace lp ComplexConjugate Lattice.WarmSeriesLimit Polynomial
open Lattice.Symbol (sea)
open Lattice.SiteMask Lattice.WarmCut
open Lattice.LatticeFourier (op)
open Continuum.TraceWeight (Represents)
open Continuum.Renyi (entropy)

namespace Lattice.WarmOperatorSea

variable {d : Type*} [Fintype d] {Γ : Set (UnitAddTorus d)}
variable (m : MeasurableSet Γ) (E : Finset (d → ℤ))

private theorem finite_weight {G I : Type*} [Fintype I]
    (w : I → Space G) (c : I → ℝ) (hn : ∀ i, ‖w i‖ ≤ 1) :
    ∃ F : Operator G →L[ℂ] ℂ,
      Represents (∑ i, (c i:ℂ) • rankOne ℂ (w i) (w i)) F ∧
      F 1 = ∑ i, (c i:ℂ) * ⟪w i,w i⟫_ℂ := by
  have hs := hasSum_fintype fun i => (c i:ℂ) • rankOne ℂ (w i) (w i)
  have hc : Summable fun i => ‖(c i:ℂ)‖ := Summable.of_finite
  obtain ⟨F,hF⟩ := ColdSpectral.traceClass_of_rank hc hn hn hs
  refine ⟨F,hF,?_⟩
  have h := WarmTrace.rank_trace_value hc hn hn hs hF (1 : Operator G)
  simpa only [one_apply_eq_self,tsum_fintype] using h

theorem v_norm (i : E) : ‖v m E i‖ ≤ 1 := by
  exact (SiteMask.contract _ _).trans
    ((LatticeFourier.contract (sea m) (u m E i)).trans_eq (u_norm m E i))

theorem cfc_split_frame (f : ℝ → ℝ) (zero : f 0 = 0)
    (symm : ∀ x, f (1-x) = f x) (q : ℝ[X])
    (hq : ∀ i : E, q.eval (mu m E i)*mu m E i = f (lambda m E i)) :
    cfc f (S m E) =
      (∑ i : E, (f (lambda m E i):ℂ) • rankOne ℂ (u m E i) (u m E i)) +
        ∑ i : E, ((q.eval (mu m E i):ℝ):ℂ) • rankOne ℂ (v m E i) (v m E i) := by
  rw [cfc_split_eq m E f zero symm q hq]
  ext x : 1
  rw [apply_poly_k,add_apply]
  simp only [sum_apply,smul_apply,rankOne_apply,hq]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have e := RCLike.real_smul_eq_coe_smul (K := ℂ)
      (f (lambda m E i)) (u m E i)
    rw [e]
    exact smul_comm _ _ _
  · apply Finset.sum_congr rfl
    intro i _
    have e := RCLike.real_smul_eq_coe_smul (K := ℂ) (q.eval (mu m E i)) (v m E i)
    rw [e]
    exact smul_comm _ _ _

/-- Every symmetric test vanishing at zero has a finite-rank relative
operator at a pure sea. The two boundary blocks give equal traces,
with no continuity or differentiability requirement at the endpoints. -/
theorem symmetric_relative (f : ℝ → ℝ) (zero : f 0 = 0)
    (symm : ∀ x, f (1-x) = f x) :
    ∃ F : Operator (d → ℤ) →L[ℂ] ℂ,
      Represents (cfc f (S m E)-cfc f (P m)) F ∧
      F 1 = ((2*SiteTrace.trace (sea m) f E:ℝ):ℂ) := by
  obtain ⟨q,hq⟩ := interpolate_weight m E f zero symm
  obtain ⟨F₁,h₁,t₁⟩ := finite_weight (u m E) (fun i => f (lambda m E i))
    (fun i => (u_norm m E i).le)
  obtain ⟨F₂,h₂,t₂⟩ := finite_weight (v m E) (fun i => q.eval (mu m E i))
    (v_norm m E)
  refine ⟨F₁+F₂,?_,?_⟩
  · rw [cfc_projection m f zero symm,sub_zero,cfc_split_frame m E f zero symm q hq]
    exact Continuum.TraceWeight.add h₁ h₂
  · rw [add_apply,t₁,t₂]
    have h : (∑ i : E, ((q.eval (mu m E i):ℝ):ℂ) * ⟪v m E i,v m E i⟫_ℂ) =
        ∑ i : E, (f (lambda m E i):ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [v_inner,← Complex.ofReal_mul,hq]
    rw [h]
    simp only [inner_self_eq_norm_sq_to_K,u_norm,one_pow,RCLike.ofReal_one,mul_one]
    have e : (∑ i : E, (f (lambda m E i):ℂ)) = (SiteTrace.trace (sea m) f E : ℂ) := by
      unfold SiteTrace.trace
      rw [Complex.ofReal_sum]
      rfl
    rw [e,← Complex.ofReal_add]
    congr 1
    ring

/-- For every positive Rényi order, the infinite-system entropy
difference at a pure sea is a trace-class operator whose trace is
twice the finite interior entropy. -/
theorem entropy_relative (hα : 0 < α) :
    ∃ F : Operator (d → ℤ) →L[ℂ] ℂ,
      Represents (cfc (entropy α) (splitAt E (op (sea m))) -
        cfc (entropy α) (op (sea m))) F ∧
      F 1 = ((2*SiteTrace.trace (sea m) (entropy α) E:ℝ):ℂ) :=
  symmetric_relative m E (entropy α) (InsertionTest.zero hα)
    (Continuum.Renyi.reflect α)

#print axioms symmetric_relative
#print axioms entropy_relative

end Lattice.WarmOperatorSea
