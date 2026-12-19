module

public import Lattice.ColdPolynomialBasis
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The variance coefficient of the cumulant basis

The integral of the quotient by the variance polynomial is finite for
each endpoint-vanishing polynomial. It gives the coefficient of the
second cumulant, since the quotient of each higher cumulant is the
derivative of an endpoint-vanishing polynomial.
-/

@[expose] public section
noncomputable section
open scoped Polynomial Classical
open Polynomial Set MeasureTheory
namespace Lattice.ColdPolynomial

theorem eval_continuous (p : ℝ[X]) : Continuous (fun x => p.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt

theorem eval_integrable (p : ℝ[X]) : IntegrableOn (fun x => p.eval x) (Ioo (0:ℝ) 1) :=
  ((eval_continuous p).intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self

def evalIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in Ioo (0:ℝ) 1, p.eval x
  map_add' p q := by
    change (∫ x in Ioo (0:ℝ) 1, (p+q).eval x) = _
    simp only [eval_add]
    exact integral_add (eval_integrable p) (eval_integrable q)
  map_smul' c p := by
    change (∫ x in Ioo (0:ℝ) 1, (c • p).eval x) = c*(∫ x in Ioo (0:ℝ) 1, p.eval x)
    simp only [smul_eq_C_mul,eval_mul,eval_C]
    exact integral_const_mul c _

theorem evalIntegral_derivative (p : ℝ[X]) : evalIntegral (derivative p) = p.eval 1-p.eval 0 := by
  change (∫ x in Ioo (0:ℝ) 1, (derivative p).eval x) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    ((eval_continuous (derivative p)).intervalIntegrable 0 1)

theorem evalIntegral_one : evalIntegral 1 = 1 := by
  change (∫ x in Ioo (0:ℝ) 1, (1:ℝ[X]).eval x) = 1
  simp only [eval_one]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_const]
  norm_num

theorem evalIntegral_derivative_bern (n : ℕ) : evalIntegral (derivative (bern (n+1))) = 0 := by
  rw [evalIntegral_derivative,(bern_endpoints n).1,(bern_endpoints n).2,sub_self]

def mass (p : ℝ[X]) : ℝ := ∫ x in Ioo (0:ℝ) 1, p.eval x/(x*(1-x))

theorem factor_quotient {p q : ℝ[X]} (h : p=variancePolynomial*q) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    p.eval x/(x*(1-x)) = q.eval x := by
  rw [h,variancePolynomial,eval_mul,eval_mul,eval_X,eval_sub,eval_one,eval_X]
  exact mul_div_cancel_left₀ _ (mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne'))

theorem factor_quotient_ae {p q : ℝ[X]} (h : p=variancePolynomial*q) :
    (fun x : ℝ => p.eval x/(x*(1-x))) =ᵐ[volume.restrict (Ioo 0 1)] fun x => q.eval x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact factor_quotient h hx

theorem mass_factor {p q : ℝ[X]} (h : p=variancePolynomial*q) : mass p = evalIntegral q :=
  integral_congr_ae (factor_quotient_ae h)

theorem quotient_integrable (p : ℝ[X]) (h0 : p.eval 0=0) (h1 : p.eval 1=0) :
    IntegrableOn (fun x => p.eval x/(x*(1-x))) (Ioo (0:ℝ) 1) := by
  obtain ⟨q,hq⟩ := factor_variance p h0 h1
  exact (eval_integrable q).congr (factor_quotient_ae hq).symm

/-- The real vector space on which the quotient integral is linear. -/
def endpointSpace : Submodule ℝ ℝ[X] where
  carrier := {p | p.eval 0=0 ∧ p.eval 1=0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨p0,p1⟩ ⟨q0,q1⟩
    change (p+q).eval 0=0 ∧ (p+q).eval 1=0
    simp [eval_add,p0,p1,q0,q1]
  smul_mem' := by
    rintro c p ⟨p0,p1⟩
    change (c • p).eval 0=0 ∧ (c • p).eval 1=0
    simp [smul_eq_C_mul,eval_mul,eval_C,p0,p1]

def massLinear : endpointSpace →ₗ[ℝ] ℝ where
  toFun p := mass p.val
  map_add' p q := by
    have hp : p.val.eval 0=0 ∧ p.val.eval 1=0 := p.property
    have hq : q.val.eval 0=0 ∧ q.val.eval 1=0 := q.property
    change mass (p.val+q.val) = mass p.val+mass q.val
    simp only [mass,eval_add,add_div]
    exact integral_add (quotient_integrable p.val hp.1 hp.2) (quotient_integrable q.val hq.1 hq.2)
  map_smul' c p := by
    change mass (c • p.val) = c * mass p.val
    simp only [mass,smul_eq_C_mul,eval_mul,eval_C,mul_div_assoc]
    exact integral_const_mul c _

theorem mass_variance : mass variancePolynomial = 1 := by
  rw [mass_factor (show variancePolynomial=variancePolynomial*1 by rw [mul_one]),evalIntegral_one]

theorem mass_higher_bern (n : ℕ) : mass (bern (n+2)) = 0 := by
  have e : bern (n+2) = variancePolynomial * derivative (bern (n+1)) := bern_succ (n+1)
  rw [mass_factor e,evalIntegral_derivative_bern]

def centeredLift : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun q := variancePolynomial*(q-C (evalIntegral q))
  map_add' p q := by
    change variancePolynomial*((p+q)-C (evalIntegral (p+q))) =
      variancePolynomial*(p-C (evalIntegral p))+variancePolynomial*(q-C (evalIntegral q))
    rw [map_add,map_add]
    ring
  map_smul' c p := by
    change variancePolynomial*((c • p)-C (evalIntegral (c • p))) = c • (variancePolynomial*(p-C (evalIntegral p)))
    rw [map_smul]
    change variancePolynomial*((c • p)-C (c*evalIntegral p)) = c • (variancePolynomial*(p-C (evalIntegral p)))
    rw [smul_eq_C_mul,smul_eq_C_mul,map_mul]
    ring

theorem center_span (q : ℝ[X]) : centeredLift q ∈ Submodule.span ℝ (Set.range (fun n : ℕ => bern (n+2))) := by
  let W := Submodule.span ℝ (Set.range (fun n : ℕ => bern (n+2)))
  refine Submodule.span_induction (p := fun p _ => centeredLift p ∈ W) ?_ ?_ ?_ ?_
    (derivative_bern_span q)
  · rintro p ⟨n,rfl⟩
    cases n with
    | zero =>
      change variancePolynomial*(derivative (bern 0)-C (evalIntegral (derivative (bern 0)))) ∈ W
      rw [bern_zero,derivative_X,evalIntegral_one,map_one,sub_self,mul_zero]
      exact W.zero_mem
    | succ n =>
      change variancePolynomial*(derivative (bern (n+1))-C (evalIntegral (derivative (bern (n+1))))) ∈ W
      rw [evalIntegral_derivative_bern,map_zero,sub_zero]
      change X*(1-X)*derivative (bern (n+1)) ∈ W
      rw [← bern_succ (n+1)]
      exact Submodule.subset_span (Set.mem_range_self n)
  · rw [map_zero]
    exact W.zero_mem
  · intro x y hx hy hx' hy'
    rw [map_add]
    exact W.add_mem hx' hy'
  · intro c x hx hx'
    rw [map_smul]
    exact W.smul_mem c hx'

/-- Every endpoint-vanishing polynomial, after its variance coefficient
is removed, belongs to the span of the cumulants of orders at least three. -/
theorem higher_span (p : ℝ[X]) (h0 : p.eval 0=0) (h1 : p.eval 1=0) :
    p-C (mass p)*(X*(1-X)) ∈
      Submodule.span ℝ (Set.range (fun n : ℕ => cumulant (Finset.univ : Finset (Fin (n+3))))) := by
  obtain ⟨q,hq⟩ := factor_variance p h0 h1
  have e : (fun n : ℕ => cumulant (Finset.univ : Finset (Fin (n+3)))) = fun n => bern (n+2) := by
    funext n
    exact bern_univ (n+2)
  rw [e,mass_factor hq,hq]
  change variancePolynomial*q-C (evalIntegral q)*variancePolynomial ∈ _
  have h : variancePolynomial*q-C (evalIntegral q)*variancePolynomial = centeredLift q := by
    change _ = variancePolynomial*(q-C (evalIntegral q))
    ring
  rw [h]
  exact center_span q

theorem higher_cumulant_mass (n : ℕ) : mass (cumulant (Finset.univ : Finset (Fin (n+3)))) = 0 := by
  rw [show cumulant (Finset.univ : Finset (Fin (n+3))) = bern (n+2) from bern_univ (n+2),mass_higher_bern]

theorem integral_decomposition (p : ℝ[X]) (h0 : p.eval 0=0) (h1 : p.eval 1=0) :
    p-C (∫ x in Ioo (0:ℝ) 1, p.eval x/(x*(1-x)))*(X*(1-X)) ∈
      Submodule.span ℝ (Set.range (fun n : ℕ => cumulant (Finset.univ : Finset (Fin (n+3))))) :=
  higher_span p h0 h1

end Lattice.ColdPolynomial
