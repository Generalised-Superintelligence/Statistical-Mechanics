module

public import Lattice.WarmBoundaryDef
public import Lattice.WarmU
public import Lattice.WarmBilinear

/-! The exact mixed-increment decomposition of the boundary monomial. -/
@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus
open scoped Classical BigOperators Lattice.Symbol Lattice.Angular
open Continuum.Directions
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem density_monomial (ha : Continuous a) (n : ℕ)
    (y : Sphere (EuclideanSpace ℝ d)) (t : ℝ) :
    density a (fun x => x^n) y t =
      -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹ *
        WarmBilinear.density (fun x => a x^k) (fun x => a x^(n-k))
          (y : EuclideanSpace ℝ d) t := by
  let v := Angular.rotate (t • (y : EuclideanSpace ℝ d))
  let g (k : ℕ) (x : UnitAddTorus d) :=
    (a x^k-a (x+v)^k)*(a x^(n-k)-a (x+v)^(n-k))
  have hg (k : ℕ) : Integrable (g k) := by
    have h : Continuous (fun x : UnitAddTorus d => a (x+v)) :=
      ha.comp (continuous_id.add continuous_const)
    exact (((ha.pow k).sub (h.pow k)).mul ((ha.pow (n-k)).sub (h.pow (n-k)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold density
  simp_rw [WarmU.monomial,mul_assoc]
  rw [← mul_assoc (4:ℝ) Real.pi (t^2)]
  change (∫ x, -∑ k ∈ Finset.Ico 1 n, (k:ℝ)⁻¹*g k x)/(4*Real.pi*t^2) = _
  rw [integral_neg,integral_finsetSum _ (fun k _ => (hg k).const_mul _),neg_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul,WarmBilinear.density,← mul_div_assoc]

#print axioms density_monomial

end Lattice.WarmBoundary
