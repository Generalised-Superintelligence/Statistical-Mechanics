module

public import Lattice.SiteTrace

/-!
# Polynomial tests of the lattice compression

Unitary diagonalization identifies the sum over the occupation
eigenvalues with the ordinary matrix trace for every monomial.
Finite linear combinations yield the polynomial tests used in
the path expansion, including the variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus Matrix
open scoped Classical ComplexOrder MatrixOrder ComplexConjugate
open Lattice.Crystal Lattice.Symbol
namespace Lattice.SiteTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_trace_power (A : Matrix ι ι ℂ) (h : A.IsHermitian) (n : ℕ) :
    (Matrix.trace (A^n)).re = ∑ i, h.eigenvalues i ^ n := by
  conv_lhs => rw [h.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,Matrix.diagonal_pow,
    Matrix.trace_diagonal,Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.pow_apply,Function.comp_apply,← Complex.ofReal_pow]

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem trace_pow (ha : Occupation a) (n : ℕ) (S : Finset (d → ℤ)) :
    trace ha (fun x => x^n) S = (Matrix.trace ((compression (coeff a) S)^n)).re :=
  (matrix_trace_power _ (Gram.positive ha S).isHermitian n).symm

theorem trace_polynomial_coefficients (ha : Occupation a) (P : Polynomial ℝ)
    (S : Finset (d → ℤ)) :
    trace ha P.eval S =
      ∑ n ∈ P.support, P.coeff n * (Matrix.trace ((compression (coeff a) S)^n)).re := by
  unfold trace
  simp_rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← Finset.mul_sum, matrix_trace_power _ (Gram.positive ha S).isHermitian n]

theorem trace_polynomial (ha : Occupation a) (P : Polynomial ℝ) (S : Finset (d → ℤ)) :
    trace ha P.eval S =
      (Matrix.trace (∑ n ∈ P.support, P.coeff n • ((compression (coeff a) S)^n))).re := by
  rw [trace_polynomial_coefficients,Matrix.trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul]

theorem trace_variance (ha : Occupation a) (S : Finset (d → ℤ)) :
    trace ha (fun x => x*(1-x)) S = Sampling.varianceTrace (coeff a) S := by
  have e : (fun x : ℝ => x*(1-x)) = (fun x => x^1-x^2) := by funext x; ring
  rw [e,trace_sub,trace_pow,trace_pow,pow_one,pow_two]
  simp only [Sampling.varianceTrace,Matrix.trace_sub,Complex.sub_re]

theorem excess_variance (ha : Occupation a) (S : Finset (d → ℤ)) :
    excess ha (fun x => x*(1-x)) S = Surface.excess a S := by
  rw [excess,trace_variance,Surface.excess,bulk]

#print axioms trace_pow
#print axioms trace_polynomial
#print axioms trace_variance
#print axioms excess_variance

end Lattice.SiteTrace
