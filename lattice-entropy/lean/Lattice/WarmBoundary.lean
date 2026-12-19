module

public import Lattice.WarmBoundaryMonomialDensity
public import Lattice.WarmBilinearIntegral

/-! Identification of integrated polynomial boundary coefficients. -/
@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus
open scoped Classical BigOperators Lattice.Symbol Lattice.Angular
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
open Lattice.Atoms Lattice.Symbol Lattice.ColdVariance
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
  {D : Set (d → ℝ)} {S : Finset (Patch (region D))}

def PowerMoments (a : UnitAddTorus d → ℝ) : Prop :=
  ∀ k : ℕ, FirstMoment (fun x => a x^k)

theorem density_monomial_integrable (ha : Continuous a) (hm : PowerMoments a)
    (n : ℕ) (y : Sphere (EuclideanSpace ℝ d)) :
    Integrable (density a (fun x => x^n) y) := by
  have e := funext (density_monomial ha n y)
  rw [e]
  apply Integrable.neg
  apply integrable_finsetSum
  intro k _
  exact (WarmBilinear.integrable (ha.pow k) (ha.pow (n-k))
    (first_squared (hm k)) (first_squared (hm (n-k))) _).const_mul _

theorem directional_monomial (ha : Continuous a) (hm : PowerMoments a)
    (n : ℕ) (y : Sphere (EuclideanSpace ℝ d)) :
    directional a (fun x => x^n) y =
      -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
        normalSeries (fun h => coeff (fun x => a x^k) h * coeff (fun x => a x^(n-k)) (-h)) y := by
  unfold directional
  simp_rw [density_monomial ha n y]
  rw [integral_neg,integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul,WarmBilinear.formula (g := fun x => a x^k) (h := fun x => a x^(n-k)) (ha.pow k) (ha.pow (n-k))
      (first_squared (hm k)) (first_squared (hm (n-k))) _]
    rfl
  · intro k _
    exact (WarmBilinear.integrable (ha.pow k) (ha.pow (n-k))
      (first_squared (hm k)) (first_squared (hm (n-k))) _).const_mul _

theorem directional_monomial_integrable (ha : Continuous a) (hm : PowerMoments a)
    (n : ℕ) (A : Partition S) :
    Integrable (directional a (fun x => x^n)) (Continuum.GraphArea.area A) := by
  have h : directional a (fun x => x^n) = fun y =>
      -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
        normalSeries (fun h => coeff (fun x => a x^k) h * coeff (fun x => a x^(n-k)) (-h)) y :=
    funext (directional_monomial ha hm n)
  rw [h]
  apply Integrable.neg
  apply integrable_finsetSum
  intro k _
  exact (normalSeries_integrable (σ := Continuum.GraphArea.area A)
    (mixed_moment (hm k) (hm (n-k)))).const_mul _

/-- The integrated boundary coefficient for every monomial, including
orders zero and one. Only continuity and first moments of Fourier
coefficients of the powers are needed. -/
theorem B_monomial (ha : Continuous a) (hm : PowerMoments a) (n : ℕ) (A : Partition S) :
    B a (fun x => x^n) A =
      -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
        (∑' h : d → ℤ, coeff (fun x => a x^k) h * coeff (fun x => a x^(n-k)) (-h) *
          (width (halfArea A) (vec h):ℂ)).re := by
  unfold B
  simp_rw [directional_monomial ha hm n]
  rw [integral_neg,integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul,normalSeries_integral A (mixed_moment (hm k) (hm (n-k)))]
  · intro k _
    exact (normalSeries_integrable (σ := Continuum.GraphArea.area A)
      (mixed_moment (hm k) (hm (n-k)))).const_mul _

#print axioms B_monomial
#print axioms directional_monomial_integrable

end Lattice.WarmBoundary
