module

public import Lattice.WarmAssemble
public import Lattice.SiteTrace

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory ContinuousLinearMap
open scoped Classical ComplexOrder MatrixOrder ComplexConjugate
open Polynomial Polynomial.Chebyshev
open Lattice.Symbol

namespace Lattice.WarmFiniteSeries

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- The ordinary finite spectral trace commutes with a scalar test's
Chebyshev expansion on the centered eigenvalue interval. -/
theorem site_trace_series (ha : Occupation a) (S : Finset (d → ℤ))
    (c : ℕ → ℝ) (f : ℝ → ℝ) {ρ : ℝ}
    (hs : ∀ x, |x| ≤ ρ →
      HasSum (fun n : ℕ => c n * (T ℝ (n:ℤ)).eval x) (f ((1+x)/2)))
    (bound : ∀ i : S, |2*(Gram.positive ha S).isHermitian.eigenvalues i-1| ≤ ρ) :
    HasSum (fun n : ℕ =>
      c n * SiteTrace.trace ha (fun s => (T ℝ (n:ℤ)).eval (2*s-1)) S)
      (SiteTrace.trace ha f S) := by
  let eig := (Gram.positive ha S).isHermitian.eigenvalues
  have one (i : S) :
      HasSum (fun n : ℕ => c n * (T ℝ (n:ℤ)).eval (2*eig i-1)) (f (eig i)) := by
    have h := hs (2*eig i-1) (bound i)
    rw [show (1+(2*eig i-1))/2 = eig i by ring] at h
    exact h
  have all := hasSum_sum (s := (Finset.univ : Finset S)) (fun i _ => one i)
  simpa only [SiteTrace.trace,eig,Finset.mul_sum] using all

/-- The same finite-sum interchange for the difference of the two
subwindow traces and their containing-window trace. -/
theorem three_trace_series (ha : Occupation a) (E U : Finset (d → ℤ))
    (c : ℕ → ℝ) (f : ℝ → ℝ) {ρ : ℝ}
    (hs : ∀ x, |x| ≤ ρ →
      HasSum (fun n : ℕ => c n * (T ℝ (n:ℤ)).eval x) (f ((1+x)/2)))
    (bound : ∀ (S : Finset (d → ℤ)) (i : S),
      |2*(Gram.positive ha S).isHermitian.eigenvalues i-1| ≤ ρ) :
    HasSum (fun n : ℕ => (c n:ℂ) *
      ((SiteTrace.trace ha (fun s => (T ℝ (n:ℤ)).eval (2*s-1)) E +
        SiteTrace.trace ha (fun s => (T ℝ (n:ℤ)).eval (2*s-1)) (U \ E) -
        SiteTrace.trace ha (fun s => (T ℝ (n:ℤ)).eval (2*s-1)) U : ℝ):ℂ))
      ((SiteTrace.trace ha f E + SiteTrace.trace ha f (U \ E) - SiteTrace.trace ha f U : ℝ):ℂ) := by
  have hE := site_trace_series ha E c f hs (bound E)
  have hC := site_trace_series ha (U \ E) c f hs (bound (U \ E))
  have hU := site_trace_series ha U c f hs (bound U)
  have h := (hE.add hC).sub hU
  have h' := h.mapL Complex.ofRealCLM
  simpa only [Complex.ofRealCLM_apply,← mul_add,← mul_sub,Complex.ofReal_mul] using h'

#print axioms three_trace_series

end Lattice.WarmFiniteSeries
