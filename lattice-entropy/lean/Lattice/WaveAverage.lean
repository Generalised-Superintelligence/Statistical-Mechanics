module

public import Lattice.WaveGenerator

/-!
# Weighted averaging in momentum space
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
namespace Lattice.WaveAverage

variable {d : Type*} [Fintype d]

theorem int {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    {f : X → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem square {a b : UnitAddTorus d → ℝ} (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ r, 0 ≤ a r) :
    (∫ r, a r*b r)^2 ≤ (∫ r, a r) * ∫ r, a r*b r^2 := by
  let x := ∫ r, a r
  let y := ∫ r, a r*b r
  let z := ∫ r, a r*b r^2
  have hx : 0 ≤ x := integral_nonneg ha
  rcases hx.eq_or_lt with e|p
  · have l : a =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg ha (int ca)).mp e.symm
    have g : y = 0 := by
      refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [l] with t u
      simp [u]
    change y^2 ≤ x*z
    rw [g,← e];simp
  have m : (∫ t, 2*x*y*(a t*b t)) ≤ (∫ t, x^2*(a t*b t^2) + y^2*a t) := by
    apply integral_mono (int (by fun_prop)) (int (by fun_prop))
    intro t
    dsimp
    linarith [mul_nonneg (ha t) (sq_nonneg (x*b t-y))]
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)),integral_const_mul,
    integral_const_mul,integral_const_mul] at m
  change 2*x*y*y ≤ x^2*z+y^2*x at m
  change y^2 ≤ x*z
  apply le_of_mul_le_mul_left _ p
  linarith

theorem mixture {a : UnitAddTorus d → ℝ} {b : UnitAddTorus d → UnitAddTorus d → ℝ}
    {f : UnitAddTorus d → ℝ} (ca : Continuous a) (ha : ∀ r, 0 ≤ a r)
    (cb : Continuous (Function.uncurry b)) (i : Integrable f)
    (k : ∀ x, f x ≤ (∫ r, a r*b x r)^2) :
    (∫ x, f x) ≤ (∫ r, a r) * ∫ r, a r * (∫ x, b x r^2) := by
  have u : Integrable (Function.uncurry fun x r => a r*b x r^2) (volume.prod volume) :=
    int ((ca.comp continuous_snd).mul (cb.pow 2))
  have e : (∫ r, a r * (∫ x, b x r^2)) = ∫ x, ∫ r, a r*b x r^2 := by
    rw [integral_integral_swap u]; simp only [integral_const_mul]
  rw [e,← integral_const_mul]
  apply integral_mono i (u.integral_prod_left.const_mul _)
  intro x
  exact (k x).trans (square ca (cb.comp (continuous_const.prodMk continuous_id)) ha)

theorem shifted {a b : UnitAddTorus d → ℝ} (ca : Continuous a) (ha : ∀ r, 0 ≤ a r)
    (cb : Continuous b) (x : UnitAddTorus d) {f : UnitAddTorus d → ℝ} (i : Integrable f)
    (k : ∀ y, f y ≤ (∫ r, a r*b (x-y-r))^2) :
    (∫ y, f y) ≤ (∫ r, a r)^2 * ∫ t, b t^2 := by
  refine (mixture (b:=fun y r => b (x-y-r)) ca ha (by unfold Function.uncurry; fun_prop) i k).trans_eq ?_
  have u (r : UnitAddTorus d) : (∫ y, b (x-y-r)^2) = ∫ t, b t^2 := by
    rw [← integral_sub_right_eq_self (fun t => b t^2) r,
      ← integral_sub_left_eq_self (fun t => b (t-r)^2) volume x]
  simp only [u,integral_mul_const]
  ring

#print axioms mixture
#print axioms shifted

end Lattice.WaveAverage
