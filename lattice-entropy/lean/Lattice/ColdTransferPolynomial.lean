module

public import Lattice.ColdTransferApprox

/-!
# Polynomial primitives with the two endpoints fixed
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Continuum
open Continuum.ResolventWeight (weight)
open Continuum.SpectrumCount (domain)
open scoped Classical
namespace Lattice.ColdTransfer

theorem polynomial_primitive (P : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, Q.eval 0 = 0 ∧ Q.derivative = P := by
  induction P using Polynomial.induction_on' with
  | add P R hP hR =>
    obtain ⟨Q,h₁,h₂⟩ := hP
    obtain ⟨S,h₃,h₄⟩ := hR
    exact ⟨Q+S,by simp [h₁,h₃],by simp [h₂,h₄]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n+1) (a/(n+1:ℝ)),by simp,?_⟩
    rw [Polynomial.derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]

theorem polynomial_integrable (R : Polynomial ℝ) : Integrable R.eval domain :=
  (R.continuous.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self

theorem polynomial_integral (R Q : Polynomial ℝ) (h₀ : Q.eval 0 = 0) (hQ : Q.derivative = R) :
    (∫ x, R.eval x ∂domain) = Q.eval 1 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (polynomial_integrable R)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1)
    Q.continuous.continuousOn (fun x _ => hQ ▸ Q.hasDerivAt x) hi
  rwa [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,h₀,sub_zero] at hd

theorem entropy_derivative_integrable {α u C : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, |deriv (Renyi.entropy α) t| ≤ C * weight u t) :
    Integrable (deriv (Renyi.entropy α)) domain := by
  refine ((weight_integrable hu).const_mul C).mono' (measurable_deriv _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0:ℝ) 1)] with t ht
  rw [Real.norm_eq_abs]
  exact hb t ht

theorem entropy_derivative_integral {α : ℝ} (hα : 0 < α) (hi : Integrable (deriv (Renyi.entropy α)) domain) :
    (∫ t, deriv (Renyi.entropy α) t ∂domain) = 0 := by
  have h := TraceTests.entropy hα
  have h₀ := entropy_endpoint_zero hα
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one h.continuous
    (fun t ht => (h.derivative t ht).hasDerivAt) ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
  rwa [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,h₀.1,h₀.2,sub_self] at j

theorem normalized_polynomial {α u r C ε : ℝ} (hα : 0 < α) (hu : u ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1) (hru : r < u) (hC : 0 ≤ C) (hε : 0 < ε)
    (hD : ∀ t ∈ Ioo (0:ℝ) 1, |deriv (Renyi.entropy α) t| ≤ C * weight u t) :
    ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧ P.eval 1 = 0 ∧
      ∀ t ∈ Ioo (0:ℝ) 1, |deriv (Renyi.entropy α) t - P.derivative.eval t| ≤ ε * weight r t := by
  let L := ∫ t, weight r t ∂domain
  have hL : 0 ≤ L := weight_integral_nonneg r
  let η := ε / (1+L)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨R,hR⟩ := weighted_approximation (entropy_derivative_continuous α) hru hu.2.le hC hη hD
  obtain ⟨Q,hQ₀,hQ⟩ := polynomial_primitive R
  have hInt : Integrable (deriv (Renyi.entropy α)) domain := entropy_derivative_integrable hu hD
  have hQ₁ : |Q.eval 1| ≤ η*L := by
    have h := norm_integral_le_of_norm_le ((weight_integrable hr).const_mul η)
      (f := fun t => R.eval t - deriv (Renyi.entropy α) t) (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0:ℝ) 1)] with t ht
        rw [Real.norm_eq_abs,abs_sub_comm]
        exact hR t ht)
    rw [integral_sub (polynomial_integrable R) hInt,polynomial_integral R Q hQ₀ hQ,
      entropy_derivative_integral hα hInt,sub_zero,Real.norm_eq_abs,integral_const_mul] at h
    exact h
  let P := Q - Polynomial.C (Q.eval 1) * Polynomial.X
  refine ⟨P,by simp [P,hQ₀],by simp [P],fun t ht => ?_⟩
  have hp : P.derivative.eval t = R.eval t - Q.eval 1 := by
    simp [P,hQ]
  have h₁ := abs_add_le (deriv (Renyi.entropy α) t - R.eval t) (Q.eval 1)
  have he : deriv (Renyi.entropy α) t - (R.eval t - Q.eval 1) =
      (deriv (Renyi.entropy α) t - R.eval t) + Q.eval 1 := by ring
  rw [hp,he]
  calc
    _ ≤ |deriv (Renyi.entropy α) t - R.eval t| + |Q.eval 1| := h₁
    _ ≤ η*weight r t + η*L := add_le_add (hR t ht) hQ₁
    _ ≤ η*weight r t + η*L*weight r t := add_le_add le_rfl
      (le_mul_of_one_le_right (mul_nonneg hη.le hL) (weight_ge_one hr.2.le ht))
    _ = ε*weight r t := by
      have he : η * (1+L) = ε := div_mul_cancel₀ _ (by linarith)
      linear_combination weight r t * he

end Lattice.ColdTransfer
