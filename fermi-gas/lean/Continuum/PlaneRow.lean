module

public import Continuum.TensorFourier

/-!
# Fourier evaluation vectors on bounded windows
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
namespace Continuum.PlaneRow

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

def row (D : Window E) (p : E) : Dom D :=
  let _ : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr (finite D).ne
  FiniteKernel.row (volume.restrict D.region) FourierRows.bounded p

theorem acts (D : Window E) (p : E) :
    row D p =ᵐ[volume.restrict D.region] fun x => conj (wave p x) := by
  let _ : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr (finite D).ne
  exact (FiniteKernel.row_finite (volume.restrict D.region) FourierRows.bounded p).coeFn_toLp

theorem pairing (D : Window E) (p : E) (f : Dom D) :
    ⟪row D p,f⟫_ℂ = value f p := by
  let _ : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr (finite D).ne
  exact FiniteKernel.pairing _ FourierRows.bounded f p

theorem measurable (D : Window E) (f : Dom D) : Measurable (value f) := by
  let _ : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr (finite D).ne
  exact FiniteKernel.measurable_pair _ FourierRows.bounded f

theorem square (D : Window E) (p : E) :
    ‖row D p‖^2 = unitMass E * volume.real D.region := by
  let _ : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr (finite D).ne
  have h : 0 ≤ unitMass E := by unfold unitMass; positivity
  unfold row
  rw [FiniteKernel.energy_eq,FiniteKernel.energy]
  simp only [FourierRows.amplitude,Real.sq_sqrt h,setIntegral_const,smul_eq_mul,mul_comm]

theorem factor (I : Window ℝ) (A : Window (Plane n)) (p : E) :
    row (product b I A) p = tensor b (row I (split b p).1) (row A (split b p).2) := by
  apply Lp.ext
  filter_upwards [acts (product b I A) p,SectionTensor.first b _ (acts I (split b p).1) A,
    SectionTensor.last b _ (acts A (split b p).2) I,
    SectionTensor.acts b (row I (split b p).1) (row A (split b p).2)] with x u v w z
  rw [u,z,v,w,TensorFourier.factor b,map_mul]

theorem energy (D : Window E) (f : Dom D) : (∫ p, ‖value f p‖^2) = ‖f‖^2 :=
  FourierContraction.full_energy D.measurable (finite D) f

theorem integrable (D : Window E) (f : Dom D) : Integrable (fun p => ‖value f p‖^2) := by
  by_cases z : f = 0
  · subst f
    simp only [← pairing D,inner_zero_right,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact integrable_zero _ _ _
  by_contra k
  have a := energy D f
  rw [integral_undef k] at a
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr z)) a.symm

end Continuum.PlaneRow
