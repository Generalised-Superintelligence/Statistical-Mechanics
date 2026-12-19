module

public import Continuum.BandEnergy

/-!
# Normalized plane waves on dilated windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.GraphWindow (Smooth)
open Continuum.Band (Window Dom finite)
open Continuum.ScaledMixed (scale)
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
open Continuum.Band (kernel)
open Continuum.FourierTrace (transform)
open Continuum.Cylinder (preserves_product)
open Continuum.SectionTensor (tensor)
open ContinuousLinearMap (adjoint)
open Continuum.PhaseModulation (value)
open Continuum.PlaneRow (row)
namespace Continuum.PlanePacket

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

def packet (A : Window (Plane n)) (r : ℝ) (y : Plane n) : Dom (scale A r) :=
  (↑(Real.sqrt (r^n)):ℂ)⁻¹ • row (scale A r) y

theorem square (A : Window (Plane n)) (p : 0 < r) (y : Plane n) :
    ‖packet A r y‖^2 = unitMass (Plane n) * volume.real A.region := by
  rw [packet,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_pow,inv_pow,Real.sq_sqrt (by positivity),PlaneRow.square,PowerEnvelope.scaled_volume _ p]
  simp only [Plane,finrank_euclideanSpace_fin]
  field_simp

theorem norm (A : Window (Plane n)) (p : 0 < r) (y : Plane n) :
    ‖packet A r y‖ = ‖row A 0‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((square A p y).trans (PlaneRow.square A 0).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem wave_pair (y z x : E) (r : ℝ) :
    wave (y + r • z) x * conj (wave y x) =
      wave z (r • x) * conj (wave 0 (r • x)) := by
  simp only [wave,phase,map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,
    inner_add_left,real_inner_smul_left,real_inner_smul_right,inner_zero_left]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (↑(Real.sqrt (unitMass E)):ℂ) _ (↑(Real.sqrt (unitMass E)):ℂ),
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem row_value (A : Window (Plane n)) (p : 0 < r) (y z : Plane n) :
    value (row (scale A r) y) (y + r⁻¹ • z) = (↑(r^n):ℂ) * value (row A 0) z := by
  let F := fun x : Plane n => wave z x * conj (wave 0 x)
  have t : value (row A 0) z = ∫ x in A.region, F x := by
    apply integral_congr_ae
    filter_upwards [PlaneRow.acts A 0] with x e
    rw [e]
  have e := volume.integral_comp_smul_of_nonneg (A.region.indicator F) r⁻¹
    (hR := inv_nonneg.mpr p.le)
  rw [inv_pow,inv_inv,Complex.real_smul] at e
  have k : Module.finrank ℝ (Plane n) = n := by simp [Plane]
  rw [k] at e
  rw [t,← integral_indicator A.measurable,← e,PhaseModulation.value,
    ← integral_indicator (scale A r).measurable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_iff' (scale A r).measurable |>.mp (PlaneRow.acts (scale A r) y)]
    with x h
  have m : x ∈ (scale A r).region ↔ r⁻¹ • x ∈ A.region := mem_smul_set_iff_inv_smul_mem₀ p.ne' A.region x
  by_cases u : x ∈ (scale A r).region
  · rw [indicator_of_mem u,indicator_of_mem (m.mp u),h u,wave_pair]
  · rw [indicator_of_notMem u,indicator_of_notMem (mt m.mpr u)]

theorem density (A : Window (Plane n)) (p : 0 < r) (y z : Plane n) :
    ‖value (packet A r y) (y + r⁻¹ • z)‖^2 = r^n * ‖value (row A 0) z‖^2 := by
  rw [← PlaneRow.pairing (scale A r),packet,inner_smul_right,PlaneRow.pairing,row_value A p,
    norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),mul_pow,
    inv_pow,Real.sq_sqrt (by positivity),mul_pow]
  field_simp

theorem integrate (A : Window (Plane n)) (p : 0 < r) (y : Plane n) (F : Plane n → ℝ) :
    (∫ w, F w * ‖value (packet A r y) w‖^2) =
      ∫ z, F (y + r⁻¹ • z) * ‖value (row A 0) z‖^2 := by
  let G := fun w => F w * ‖value (packet A r y) w‖^2
  have e := volume.integral_comp_smul_of_nonneg (fun w => G (y+w)) r⁻¹
    (hR := inv_nonneg.mpr p.le)
  rw [integral_add_left_eq_self G,inv_pow,inv_inv,smul_eq_mul,
    show Module.finrank ℝ (Plane n) = n by simp [Plane]] at e
  apply mul_left_cancel₀ (pow_ne_zero n p.ne')
  change r^n * (∫ w, G w) = _
  rw [← e,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by dsimp [G]; rw [density A p]; ring

end Continuum.PlanePacket
