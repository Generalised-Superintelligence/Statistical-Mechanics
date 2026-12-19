module

public import Lattice.WarmTraceRank
public import Lattice.SitePowerAlgebra
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Polynomial difference traces expressed in a single fixed trace weight. -/

@[expose] public section
noncomputable section
open Filter Topology Polynomial ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace BigOperators Polynomial
open Continuum.TraceWeight (Represents)
open Lattice.WarmTrace
namespace Lattice.WarmLink

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem aeval_sub_sum (A B : Op H) (p : ℝ[X]) :
    Polynomial.aeval A p - Polynomial.aeval B p =
      ∑ k ∈ p.support, (p.coeff k:ℂ) • (A^k-B^k) := by
  simp only [Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub,← Algebra.smul_def,Complex.coe_smul]

/-- One insertion in a monomial, tested against the fixed trace weight.
Both occurrences of the trimming operator remain in the test. -/
def test (A B P : Op H) (k j : ℕ) : Op H := (P*B^(k-1-j))*(A^j*P)

omit [CompleteSpace H] in
theorem power_diagonal {A B P D : Op H} {F : Weight H}
    (hD : Represents D F) (h : A-B = P*D*P)
    {I : Type u} (b : HilbertBasis I ℂ H) (k : ℕ) :
    HasSum (fun i => ⟪b i,(A^k-B^k) (b i)⟫_ℂ)
      (∑ j ∈ Finset.range k, F (test A B P k j)) := by
  have hsum := hasSum_sum (s := Finset.range k)
    (fun j _ => hD b (A^j*P) (P*B^(k-1-j)))
  refine hsum.congr_fun (fun i => ?_)
  rw [Lattice.SitePower.pow_diff,h,sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- The real polynomial difference has a trace determined by the finite
sum of tests against a representation of the single difference operator. -/
theorem polynomial_value {A B P D : Op H} {F G : Weight H}
    (hD : Represents D G) (h : A-B = P*D*P) (p : ℝ[X])
    (hF : Represents (Polynomial.aeval A p-Polynomial.aeval B p) F) :
    F 1 = ∑ k ∈ p.support, (p.coeff k:ℂ) *
      ∑ j ∈ Finset.range k, G (test A B P k j) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  have h1 := hF b 1 1
  simp only [one_mul] at h1
  have hsum := hasSum_sum (s := p.support) (fun k _ =>
    (power_diagonal hD h b k).mul_left (p.coeff k:ℂ))
  have h2 := hsum.congr_fun (g := fun i =>
    ⟪b i,(Polynomial.aeval A p-Polynomial.aeval B p) (b i)⟫_ℂ) (fun i => by
      rw [aeval_sub_sum,sum_apply,inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_apply,inner_smul_right])
  exact h1.unique h2

#print axioms polynomial_value

end Lattice.WarmLink
