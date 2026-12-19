module

public import Lattice.ColdTransferTrace
public import Lattice.ColdPolynomialIntegral

/-!
# The reference coefficient for a polynomial with zero endpoints

The same weighted derivative norm bounds the scalar coefficient.
Integration by parts identifies it with the variance-normalized
integral on the interval, with no boundary contribution.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum
open Continuum.SpectrumCount (domain)
open Continuum.ResolventWeight (weight)
open Continuum.ShiftIntegral (coefficient)
open scoped Classical
namespace Lattice.ColdTransfer

theorem reference_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt LogShift.reference (-(1/(t*(1-t)))) t := by
  have h₁ := (hasDerivAt_id' t).log ht.1.ne'
  have h₂ := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).log (sub_pos.mpr ht.2).ne'
  have h := (h₁.sub h₂).neg
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply,zero_sub]
    field_simp [ht.1.ne',(sub_pos.mpr ht.2).ne']
    ring

theorem product_reference_continuous (P : Polynomial ℝ) (h₀ : P.eval 0 = 0) (h₁ : P.eval 1 = 0) :
    Continuous (fun t => P.eval t * LogShift.reference t) := by
  obtain ⟨Q,hQ⟩ := Lattice.ColdPolynomial.factor_variance P h₀ h₁
  have he : (fun t => P.eval t * LogShift.reference t) =
      fun t => Q.eval t * (t*((1-t)*Real.log (1-t)) - (1-t)*(t*Real.log t)) := by
    funext t
    rw [hQ,Lattice.ColdPolynomial.variancePolynomial,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,LogShift.reference,LogisticLaw.logit]
    ring
  rw [he]
  exact Q.continuous.mul
    ((continuous_id.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
      ((continuous_const.sub continuous_id).mul Real.continuous_mul_log))

theorem polynomial_log_finite (P : Polynomial ℝ) :
    Integrable (fun t => Complex.ofReal (deriv P.eval t)*LogShift.density t) domain := by
  obtain ⟨C,_,hC⟩ := polynomial_derivative_bounded P
  exact LogResolvent.finite (LogShift.tails zero_lt_one) hC

theorem polynomial_real_log_finite (P : Polynomial ℝ) :
    Integrable (fun t => P.derivative.eval t * LogShift.reference t) domain := by
  have h := polynomial_log_finite P
  simp_rw [P.deriv,LogShift.density,← Complex.ofReal_mul] at h
  exact h.re

theorem reference_polynomial (P : Polynomial ℝ) (h₀ : P.eval 0 = 0) (h₁ : P.eval 1 = 0) :
    coefficient domain LogShift.density P.eval =
      Complex.ofReal (∫ t in Ioo (0:ℝ) 1, P.eval t/(t*(1-t))) := by
  have hReal := polynomial_real_log_finite P
  have hQuot := Lattice.ColdPolynomial.quotient_integrable P h₀ h₁
  have hder (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => P.eval t * LogShift.reference t)
        (P.derivative.eval t * LogShift.reference t - P.eval t/(t*(1-t))) t := by
    convert (P.hasDerivAt t).mul (reference_derivative ht) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (product_reference_continuous P h₀ h₁).continuousOn hder
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hReal.sub' hQuot))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,h₀,h₁,zero_mul,zero_mul,sub_zero] at h
  change (∫ t, P.derivative.eval t * LogShift.reference t - P.eval t/(t*(1-t)) ∂domain) = 0 at h
  rw [integral_sub hReal hQuot,sub_eq_zero] at h
  rw [coefficient]
  simp_rw [P.deriv,LogShift.density,← Complex.ofReal_mul,integral_complex_ofReal]
  exact congrArg Complex.ofReal h

theorem scalar_cost {α r ε : ℝ} (hα : 0 < α) (hr : r ∈ Ioo (0:ℝ) 1) (hε : 0 ≤ ε)
    (P : Polynomial ℝ) (h₀ : P.eval 0 = 0) (h₁ : P.eval 1 = 0)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, |deriv (Renyi.entropy α) t - P.derivative.eval t| ≤ ε*weight r t) :
    |(∫ t in Ioo (0:ℝ) 1, P.eval t/(t*(1-t))) - TraceExcess.weight α| ≤
      ε*((2+(r/2)⁻¹)*massConstant r) := by
  have hs := EndpointShift.weighted (LogShift.tails (half_pos hr.1)) hr
  have hc := coefficient_comparison hs hε (LogShift.entropy hα) (polynomial_log_finite P)
    (fun t ht => by rw [P.deriv]; exact h t ht)
  rw [LogisticCoordinate.entropy hα,reference_polynomial P h₀ h₁,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm,mass_scaling] at hc
  exact hc

end Lattice.ColdTransfer
