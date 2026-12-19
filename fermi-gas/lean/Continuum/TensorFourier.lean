module

public import Continuum.SectionTensor

/-!
# Exact factorization of the Fourier compression on a product window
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
open Continuum.Band (kernel)
open Continuum.FourierTrace (transform)
open Continuum.Cylinder (preserves_product)
open Continuum.SectionTensor (tensor)
open ContinuousLinearMap (adjoint)
namespace Continuum.TensorFourier

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
include b in
theorem mass : unitMass E = unitMass ℝ * unitMass (Plane n) := by
  simp [unitMass,SectionCoordinates.dimension b,Plane,pow_succ,mul_comm,mul_left_comm]

omit [FiniteDimensional ℝ E] in
theorem factor (p x : E) :
    wave p x = wave (split b p).1 (split b x).1 * wave (split b p).2 (split b x).2 := by
  have j : 0 ≤ unitMass ℝ := by unfold unitMass; positivity
  have e : ⟪p,x⟫_ℝ = ⟪(split b p).1,(split b x).1⟫_ℝ +
      ⟪(split b p).2,(split b x).2⟫_ℝ := by
    rw [SectionCoordinates.dot b,Real.inner_apply,mul_comm]
  simp only [wave,phase,e,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add,
    mass b,Real.sqrt_mul j,Complex.ofReal_mul]
  ring

theorem pairing (f : Dom I) (g : Dom A) (p : E) :
    PhaseModulation.value (tensor b f g) p =
      PhaseModulation.value f (split b p).1 * PhaseModulation.value g (split b p).2 := by
  unfold PhaseModulation.value
  refine Eq.trans (integral_congr_ae ?_) (SectionTensor.factor b I A
    (fun t => wave (split b p).1 t * f t) (fun y => wave (split b p).2 y * g y))
  filter_upwards [SectionTensor.acts b f g] with x u
  rw [u,factor b]
  ring

theorem fourier (f : Dom I) (g : Dom A) (J : Window ℝ) (B : Window (Plane n)) :
    transform (finite (product b I A)) (finite (product b J B)) (tensor b f g) =
      tensor b (I:=J) (A:=B) (transform (finite I) (finite J) f)
        (transform (finite A) (finite B) g) := by
  apply Lp.ext
  filter_upwards [FourierTrace.integral_form _ _ (tensor b f g),
    SectionTensor.first b _ (FourierTrace.integral_form (finite I) (finite J) f) B,
    SectionTensor.last b _ (FourierTrace.integral_form (finite A) (finite B) g) J,
    SectionTensor.acts b (I:=J) (A:=B) (transform (finite I) (finite J) f)
      (transform (finite A) (finite B) g)] with x u v w z
  rw [u,z,v,w]
  exact pairing b f g x

theorem conjugate (f : Dom I) (g : Dom A) :
    star (tensor b f g) = tensor b (star f) (star g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (tensor b f g),SectionTensor.acts b f g,
    SectionTensor.first b _ (Lp.coeFn_star f) A,SectionTensor.last b _ (Lp.coeFn_star g) I,
    SectionTensor.acts b (star f) (star g)] with x u v w z j
  simp only [u,Pi.star_apply,v,j,w,z,star_mul,mul_comm]

theorem backward (X Γ : Window E) (g : Dom Γ) :
    adjoint (transform (finite X) (finite Γ)) g = star (transform (finite Γ) (finite X) (star g)) :=
  by simpa using FourierPairing.reverse (finite Γ) (finite X) (star g)

theorem compression (f : Dom I) (g : Dom A) (J : Window ℝ) (B : Window (Plane n)) :
    kernel (product b I A) (product b J B) (tensor b f g) =
      tensor b (kernel I J f) (kernel A B g) := by
  simp only [kernel,FourierTrace.correlation,ContinuousLinearMap.comp_apply,fourier,
    backward,conjugate]

end Continuum.TensorFourier
