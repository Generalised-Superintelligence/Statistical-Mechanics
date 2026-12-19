module

public import Lattice.WarmDifferenceCost
public import Lattice.WarmCheb

@[expose] public section

noncomputable section
open scoped Classical InnerProductSpace
open Continuum.RankBound (Cost)

namespace Lattice.WarmDifference

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The quadratic rank-expansion cost of a Chebyshev difference
of two self-adjoint contractions on a complex Hilbert space. -/
theorem chebyshev_cost {A B : Op H} {M : ℝ} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) (h : Cost (A-B) 1 M) (n : ℕ) :
    Cost ((Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (n:ℤ))) -
      (Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (n:ℤ)))) 1 ((n:ℝ)^2*M) :=
  difference_cost_general h (fun n ↦ WarmCheb.U_bound hA hAn n)
    (fun n ↦ WarmCheb.T_bound hB hBn n) n

theorem chebyshev_cost_succ {A B : Op H} {M : ℝ} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) (h : Cost (A-B) 1 M) (n : ℕ) :
    Cost ((Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (n:ℤ))) -
      (Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (n:ℤ)))) 1 (((n:ℝ)+1)^2*M) := by
  apply (Continuum.RankBound.mono (chebyshev_cost hA hB hAn hBn h n))
  have hM := Continuum.RankBound.nonneg h
  gcongr
  linarith

end Lattice.WarmDifference
