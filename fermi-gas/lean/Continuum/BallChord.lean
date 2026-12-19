module

public import Continuum.Cylinder

/-!
# Disintegration of a round Fermi sea into parallel one-dimensional bands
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
namespace Continuum.BallChord

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}

def radius (y : Plane n) := Real.sqrt (1 - ‖y‖^2)

def band (y : Plane n) : Window ℝ :=
  ⟨Ioo (-radius y) (radius y),measurableSet_Ioo,isBounded_Ioo _ _⟩

theorem continuous : Continuous (radius (n:=n)) := by unfold radius;fun_prop

theorem nonneg (y : Plane n) : 0 ≤ radius y := Real.sqrt_nonneg _

theorem positive {y : Plane n} (h : y ∈ (reference (Plane n)).region) : 0 < radius y := by
  have e : ‖y‖ < 1 := by simpa [reference] using h
  exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])

theorem member (s : ℝ) (y : Plane n) :
    s ∈ (band y).region ↔ s^2 + ‖y‖^2 < 1 := by
  change s ∈ Ioo _ _ ↔ _
  rw [mem_Ioo,← abs_lt,radius,Real.lt_sqrt (abs_nonneg _),sq_abs]
  constructor <;> intro <;> linarith

theorem included (y : Plane n) : (band y).region ⊆ (reference ℝ).region := by
  intro s j
  have k := (member s y).mp j
  change s ∈ ball (0:ℝ) 1
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
  constructor <;> nlinarith [sq_nonneg ‖y‖]

theorem base_mem {s : ℝ} {y : Plane n} (k : s ∈ (band y).region) :
    y ∈ (reference (Plane n)).region := by
  have h := (member s y).mp k
  change y ∈ ball (0:Plane n) 1
  rw [mem_ball,dist_zero_right]
  nlinarith [sq_nonneg s]

omit [FiniteDimensional ℝ E] in
theorem criterion (x : E) :
    x ∈ (reference E).region ↔ (split b x).1 ∈ (band (split b x).2).region := by
  change x ∈ ball (0:E) 1 ↔ _
  rw [member,← SectionCoordinates.pythagoras,mem_ball,dist_zero_right]
  constructor <;> intro <;> nlinarith [norm_nonneg x]

omit [FiniteDimensional ℝ E] in
theorem inverse (s : ℝ) (y : Plane n) :
    (split b).symm (s,y) ∈ (reference E).region ↔ s ∈ (band y).region := by
  rw [criterion b,MeasurableEquiv.apply_symm_apply]

theorem disintegrate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (h : IntegrableOn f (reference E).region) :
    (∫ x in (reference E).region, f x) =
      ∫ y in (reference (Plane n)).region,
        ∫ s in (band y).region, f ((split b).symm (s,y)) := by
  let g := (reference E).region.indicator f
  have k : Integrable g := (integrable_indicator_iff (reference E).measurable).mpr h
  have j := (preserves b).symm
  have e := (j.integrable_comp_emb (split b).symm.measurableEmbedding).mpr k
  change Integrable (fun z : ℝ × Plane n => g ((split b).symm z)) (volume.prod volume) at e
  rw [← integral_indicator (reference E).measurable,← j.integral_comp' g]
  refine (integral_prod_symm _ e).trans ?_
  rw [← integral_indicator (reference (Plane n)).measurable]
  congr 1
  ext y
  by_cases v : y ∈ (reference (Plane n)).region
  · rw [indicator_of_mem v,← integral_indicator (band y).measurable]
    congr 1
    ext s
    simp only [g,indicator,inverse b]
  rw [indicator_of_notMem v]
  exact integral_eq_zero_of_ae (ae_of_all _ fun s =>
    indicator_of_notMem (fun m => v (base_mem ((inverse b s y).mp m))) _)

end Continuum.BallChord
