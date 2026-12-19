module

public import Continuum.IntervalExcess

/-!
# Reducing the universal coefficient to a fixed-width trace limit
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.GraphWindow (Smooth)
open Continuum.Band (Window Dom finite)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.Rectangles (box)
open Continuum.WidthOperator (Valid)
open Continuum.SlabLimit (Law sectionBox)
open Continuum.CountKernel (unitMass)
open Continuum.FourierRows (wave phase)
open Continuum.SectionCoordinates (Plane split preserves)
open Continuum.Cylinder (product interval base)
open Continuum.RoundWindow (reference)
open Continuum.Dilation (leave loss)
open Continuum.ProjectedArea (half)
open Continuum.BallChord (band radius)
open Continuum.IntervalExcess (line)
open Continuum.UniversalExcess (scalar)
namespace Continuum.ChordAverage

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}

def mean (α : ℝ) (n : ℕ) (L : ℝ) :=
  unitMass (Plane n) * ∫ y in (reference (Plane n)).region, line α (L*radius y)

theorem limit (p : 0 < α) (n : ℕ) :
    Tendsto (mean α n) atTop
      (𝓝 (unitMass (Plane n) * IntervalExcess.constant α *
        volume.real (reference (Plane n)).region)) := by
  obtain ⟨K,k,g⟩ := IntervalExcess.bounded p
  let B := (reference (Plane n)).region
  let f (L : ℝ) (y : Plane n) := line α (L*radius y)
  have e : Tendsto (fun L => ∫ y in B, f L y) atTop
      (𝓝 (∫ _y in B, IntervalExcess.constant α)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun L => ((IntervalExcess.continuous p).comp
        (continuous_const.mul BallChord.continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun L => ae_of_all _ fun y => ?_)
      (integrableOn_const (finite (reference (Plane n))).ne) ?_
    · rw [Real.norm_eq_abs]
      exact g _
    filter_upwards [ae_restrict_mem (reference (Plane n)).measurable] with y j
    exact (IntervalExcess.limit p).comp (tendsto_id.atTop_mul_const (BallChord.positive j))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at e
  rw [mul_assoc]
  exact e.const_mul _

def TangentialLimit (α : ℝ) :=
  ∀ L : ℝ, 1 ≤ L → ∀ A : Window (Plane n),
    Tendsto (fun r : ℝ =>
      value α (product b (interval L) (scale A r)) (reference E) / r^n)
      atTop (𝓝 (volume.real A.region * mean α n L))

theorem law (h : TangentialLimit b α) : Law b α (reference E) n 0 (mean α n) := by
  intro L l w v
  rw [← Cylinder.lengths v]
  apply (h L l (base w)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
  rw [Cylinder.section_eq b w L p]

theorem reduce (p : 0 < α) (h : TangentialLimit b α) :
    scalar E α n = unitMass (Plane n) * IntervalExcess.constant α := by
  have y := SlabCalibration.identify b (RoundWindow.atlas E) p RoundWindow.smooth
    (SectionCoordinates.dimension b) (law b h) (limit p n)
  rw [BallProjection.projection b] at y
  have k : 0 < volume.real (reference (Plane n)).region :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume
      (show (ball (0:Plane n) 1).Nonempty from ⟨0,mem_ball_self zero_lt_one⟩)).ne'
      (finite (reference (Plane n))).ne
  exact mul_right_cancel₀ k.ne' y

end Continuum.ChordAverage
