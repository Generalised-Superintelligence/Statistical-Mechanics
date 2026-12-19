module

public import Lattice.ColdPolynomial
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The cumulant basis of endpoint-vanishing polynomials

After dividing by the variance polynomial, the cumulants are the
derivatives of the preceding cumulants. They have one polynomial in
each degree, with nonzero leading coefficient, hence span every
polynomial by leading-term cancellation.
-/

@[expose] public section
noncomputable section
open scoped Polynomial Classical
open Polynomial
namespace Lattice.ColdPolynomial

def variancePolynomial : ℝ[X] := X*(1-X)

theorem one_sub_X_ne_zero : (1-X : ℝ[X]) ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp at e

theorem variancePolynomial_ne_zero : variancePolynomial ≠ 0 :=
  mul_ne_zero X_ne_zero one_sub_X_ne_zero

theorem variancePolynomial_degree : variancePolynomial.natDegree = 2 := by
  have h : (1-X : ℝ[X]) = -(X-C 1) := by rw [map_one]; ring
  rw [variancePolynomial,natDegree_mul X_ne_zero one_sub_X_ne_zero,natDegree_X,h,natDegree_neg,natDegree_X_sub_C]

theorem bern_degree (n : ℕ) : (bern n).natDegree = n+1 := by
  induction n with
  | zero => rw [bern_zero,natDegree_X]
  | succ n ih =>
    have dn : derivative (bern n) ≠ 0 := derivative_ne_zero.mpr (by rw [ih]; omega)
    rw [bern_succ,← variancePolynomial,natDegree_mul variancePolynomial_ne_zero dn,
      variancePolynomial_degree,natDegree_derivative,ih]
    omega

theorem bern_endpoints (n : ℕ) : (bern (n+1)).eval 0 = 0 ∧ (bern (n+1)).eval 1 = 0 := by
  rw [bern_succ]
  constructor <;> simp

theorem derivative_bern_degree (n : ℕ) : (derivative (bern n)).natDegree = n := by
  rw [natDegree_derivative,bern_degree]
  omega

theorem derivative_bern_ne_zero (n : ℕ) : derivative (bern n) ≠ 0 :=
  derivative_ne_zero.mpr (by rw [bern_degree]; omega)

theorem derivative_bern_span (p : ℝ[X]) :
    p ∈ Submodule.span ℝ (Set.range (fun n : ℕ => derivative (bern n))) := by
  let W := Submodule.span ℝ (Set.range (fun n : ℕ => derivative (bern n)))
  apply degree_lt_wf.induction p
  intro r ih
  by_cases h : r=0
  · rw [h]
    exact W.zero_mem
  let u := derivative (bern r.natDegree)
  let c := r.leadingCoeff/u.leadingCoeff
  have hu : u ≠ 0 := derivative_bern_ne_zero _
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr h) (leadingCoeff_ne_zero.mpr hu)
  have d : r.degree = (c • u).degree := by
    rw [smul_eq_C_mul,degree_C_mul hc,degree_eq_natDegree h,degree_eq_natDegree hu]
    change (↑r.natDegree : WithBot ℕ) = ↑(derivative (bern r.natDegree)).natDegree
    rw [derivative_bern_degree]
  have lc : r.leadingCoeff = (c • u).leadingCoeff := by
    rw [smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C]
    dsimp only [c]
    field_simp [leadingCoeff_ne_zero.mpr hu]
  have hsub := degree_sub_lt_left d h lc
  have hm := ih (r-c • u) hsub
  have huW : u ∈ W := Submodule.subset_span (Set.mem_range_self r.natDegree)
  have hv := W.smul_mem c huW
  have e := W.add_mem hm hv
  simpa only [sub_add_cancel] using e

theorem factor_variance (p : ℝ[X]) (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) :
    ∃ q : ℝ[X], p = variancePolynomial*q := by
  have d0 : X ∣ p := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,h0])
  obtain ⟨r,hr⟩ := d0
  have hroot : r.IsRoot 1 := by
    rw [hr,eval_mul,eval_X,one_mul] at h1
    exact h1
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hroot
  refine ⟨-q,?_⟩
  rw [hr,hq,variancePolynomial,map_one]
  ring

end Lattice.ColdPolynomial
