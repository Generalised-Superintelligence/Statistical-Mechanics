module

public import Lattice.WarmBoundary
public import Lattice.WarmUAlgebra

/-! Linearity of the integrated boundary coefficient for polynomial tests. -/
@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus Polynomial
open scoped Classical BigOperators Lattice.Symbol Lattice.Angular Polynomial
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
open Lattice.Atoms Lattice.Symbol Lattice.ColdVariance
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
  {D : Set (d → ℝ)} {S : Finset (Patch (region D))}

theorem inner_monomial_integrable (ha : Continuous a) (n : ℕ) (v : UnitAddTorus d) :
    Integrable (fun x => WarmU.U (fun t => t^n) (a x) (a (x+v))) := by
  have h : Continuous (fun x : UnitAddTorus d => a (x+v)) :=
    ha.comp (continuous_id.add continuous_const)
  have c : Continuous (fun x => WarmU.U (fun t => t^n) (a x) (a (x+v))) := by
    simp_rw [WarmU.monomial]
    apply Continuous.neg
    apply continuous_finsetSum
    intro k _
    exact ((continuous_const.mul ((ha.pow k).sub (h.pow k))).mul ((ha.pow (n-k)).sub (h.pow (n-k))))
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem density_polynomial (ha : Continuous a) (p : ℝ[X])
    (y : Sphere (EuclideanSpace ℝ d)) (t : ℝ) :
    density a p.eval y t =
      ∑ n ∈ p.support, p.coeff n * density a (fun x => x^n) y t := by
  unfold density
  simp_rw [WarmU.polynomial]
  rw [integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul,mul_div_assoc]
  · intro n _
    exact (inner_monomial_integrable ha n _).const_mul _

theorem density_polynomial_integrable (ha : Continuous a) (hm : PowerMoments a)
    (p : ℝ[X]) (y : Sphere (EuclideanSpace ℝ d)) :
    Integrable (density a p.eval y) := by
  have e := funext (density_polynomial ha p y)
  rw [e]
  exact integrable_finsetSum _ (fun n _ => (density_monomial_integrable ha hm n y).const_mul _)

theorem directional_polynomial (ha : Continuous a) (hm : PowerMoments a)
    (p : ℝ[X]) (y : Sphere (EuclideanSpace ℝ d)) :
    directional a p.eval y =
      ∑ n ∈ p.support, p.coeff n * directional a (fun x => x^n) y := by
  unfold directional
  simp_rw [density_polynomial ha p y]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro k _
    exact (density_monomial_integrable ha hm k y).const_mul _

theorem directional_polynomial_integrable (ha : Continuous a) (hm : PowerMoments a)
    (p : ℝ[X]) (A : Partition S) :
    Integrable (directional a p.eval) (Continuum.GraphArea.area A) := by
  have e := funext (directional_polynomial ha hm p)
  rw [e]
  exact integrable_finsetSum _ (fun k _ => (directional_monomial_integrable ha hm k A).const_mul _)

theorem B_polynomial (ha : Continuous a) (hm : PowerMoments a) (p : ℝ[X]) (A : Partition S) :
    B a p.eval A = ∑ n ∈ p.support, p.coeff n * B a (fun x => x^n) A := by
  unfold B
  simp_rw [directional_polynomial ha hm p]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro k _
    exact (directional_monomial_integrable ha hm k A).const_mul _

/-- Explicit mixed Fourier-width formula for every real polynomial. -/
theorem B_polynomial_formula (ha : Continuous a) (hm : PowerMoments a) (p : ℝ[X]) (A : Partition S) :
    B a p.eval A =
      -∑ n ∈ p.support, p.coeff n *
        ∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
          (∑' h : d → ℤ, coeff (fun x => a x^k) h * coeff (fun x => a x^(n-k)) (-h) *
            (width (halfArea A) (vec h):ℂ)).re := by
  rw [B_polynomial ha hm p A]
  simp only [B_monomial ha hm, mul_neg,Finset.sum_neg_distrib]

#print axioms B_polynomial_formula

end Lattice.WarmBoundary
