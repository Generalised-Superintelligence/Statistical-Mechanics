module

public import Lattice.PulseExterior

/-!
# Integrating the tangent limit, including vanishing normal projections
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
open scoped RealInnerProductSpace Lattice.Symbol Lattice.Angular ENNReal
open UnitAddTorus
open Lattice.LevelChart (Coordinates lift)
open Lattice.ThresholdVariance (shift)
open Continuum.ThresholdBand (slope Chart)
open Continuum.Directions (Sphere)
open Lattice.PulseBand (sample scaled tails bounded)
open Lattice.PulseSlice (line major norm_scale slope_scale)
open Lattice.PulseTangent (linear shrink)
open Continuum.Directions (width unit)
open Lattice.LevelCold (normals)
open Lattice.Cooling (occupation)
namespace Lattice.PulseNormal

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}
variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)} {B r : ℝ}
variable (a : Chart volume σ S g (shift g) B r)

include a in
theorem speed (x : X) : (S.speed x)⁻¹ ≤ B := by
  have l := a.line 0 (by simpa using a.positive.le) x
  have w := l.variation 0
  rw [abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at w
  rw [← w]
  exact (le_abs_self _).trans (l.jacobian _)

def kernel (S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)) (F : ℝ → ℝ → ℝ)
    (y : EuclideanSpace ℝ d) (z : ℝ) (x : X) :=
  (S.speed x)⁻¹*(phi F (slope S y x*z)/z^2)

theorem measurable (h : Model F 0 q K) (y : EuclideanSpace ℝ d) :
    Measurable (Function.uncurry (kernel S F y)) := by
  have m : Measurable (fun x => ⟪S.normal x,y⟫) :=
    (continuous_id.inner continuous_const).measurable.comp S.meas
  have n : Measurable (fun x => slope S y x) := S.valid.mul m
  exact (S.valid.comp measurable_snd).inv.mul
    (((PulseLine.measurable h).comp ((n.comp measurable_snd).mul measurable_fst)).div
      (measurable_fst.pow_const 2))

variable [IsFiniteMeasure σ]

include a in
theorem integrable (b : 0 ≤ B) (h : Model F 0 q K) (y : Sphere (EuclideanSpace ℝ d)) :
    Integrable (Function.uncurry (kernel S F (y:EuclideanSpace ℝ d))) (volume.prod σ) := by
  obtain ⟨V,u⟩ := S.bounded
  refine (((PulseIntegral.majorant_integrable (2*K*mass q) V).const_mul B).comp_fst σ).mono'
    (measurable h _).aestronglyMeasurable (ae_of_all _ ?_)
  rintro ⟨z,x⟩
  have proj : |slope S (y:EuclideanSpace ℝ d) x| ≤ V := by
    rw [Continuum.ThresholdBand.slope,abs_mul,abs_of_pos (S.positive x)]
    have j := LevelCold.normal_projection S x (y:EuclideanSpace ℝ d)
    rw [unit] at j
    exact (mul_le_of_le_one_right (S.positive x).le j).trans (u x)
  change ‖kernel S F (y:EuclideanSpace ℝ d) z x‖ ≤ _
  rw [Real.norm_eq_abs,kernel,abs_mul,abs_of_pos (inv_pos.mpr (S.positive x))]
  exact mul_le_mul (speed a x) (PulseScaling.bound h proj z) (abs_nonneg _) b

theorem normal (h : Model F 0 q K) (y : EuclideanSpace ℝ d) (x : X) :
    (∫ z : ℝ, kernel S F y z x) = (2*total F 0)*|⟪S.normal x,y⟫| := by
  rw [show (fun z => kernel S F y z x) =
    (fun z => (S.speed x)⁻¹*(phi F (slope S y x*z)/z^2)) from rfl,
    integral_const_mul,PulseScaling.integrate h,Continuum.ThresholdBand.slope,abs_mul,
    abs_of_pos (S.positive x)]
  field_simp [(S.positive x).ne']

include a in
theorem integrate (b : 0 ≤ B) (h : Model F 0 q K) (y : Sphere (EuclideanSpace ℝ d)) :
    (∫ z : ℝ, (2*∫ x, (S.speed x)⁻¹*phi F (slope S (z • (y:EuclideanSpace ℝ d)) x) ∂σ)/z^2) =
      (4*total F 0)*width (normals σ S) (y:EuclideanSpace ℝ d) := by
  have e (z : ℝ) :
      (2*∫ x, (S.speed x)⁻¹*phi F (slope S (z • (y:EuclideanSpace ℝ d)) x) ∂σ)/z^2 =
        2*∫ x, kernel S F y z x ∂σ := by
    rw [mul_div_assoc,← integral_div]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [slope_scale,mul_comm z,kernel,mul_div_assoc]
  simp_rw [e]
  rw [integral_const_mul,integral_integral_swap (integrable a b h y)]
  simp_rw [normal h]
  rw [integral_const_mul,LevelCold.width_normals]
  ring

#print axioms integrate

end Lattice.PulseNormal
