module

public import Continuum.SlabCalibration

/-!
# Orthonormal coordinates along the normal and the tangent plane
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
namespace Continuum.SectionCoordinates

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}

abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin n)

def split : E ≃ᵐ ℝ × Plane n :=
  ((b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

theorem preserves : MeasurePreserving (split b) volume volume := by
  have v := (PiLp.volume_preserving_ofLp (Fin (n+1))).comp b.measurePreserving_measurableEquiv
  have j := (volume_preserving_piFinSuccAbove (n:=n) (fun _ => ℝ) 0).comp v
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))).comp j

section
omit [FiniteDimensional ℝ E]

theorem first (x : E) : (split b x).1 = ⟪b 0,x⟫_ℝ := by
  change b.repr x 0 = _
  rw [b.repr_apply_apply]

theorem next (x : E) (j : Fin n) : (split b x).2 j = ⟪b j.succ,x⟫_ℝ := by
  change b.repr x ((0 : Fin (n+1)).succAbove j) = _
  rw [Fin.succAbove_zero_apply,b.repr_apply_apply]

theorem dot (x y : E) :
    ⟪x,y⟫_ℝ = (split b x).1 * (split b y).1 + ⟪(split b x).2,(split b y).2⟫_ℝ := by
  rw [← b.sum_inner_mul_inner,Fin.sum_univ_succ,PiLp.inner_apply,first,first,
    real_inner_comm (b 0) x]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change _ = ⟪(split b x).2 j,(split b y).2 j⟫_ℝ
  rw [next,next,real_inner_comm (b j.succ) x,Real.inner_apply,mul_comm]

theorem pythagoras (x : E) :
    ‖x‖^2 = (split b x).1^2 + ‖(split b x).2‖^2 := by
  rw [← real_inner_self_eq_norm_sq,dot b x x,real_inner_self_eq_norm_sq,pow_two ((split b x).1)]

theorem coordinate (x : E) (a : ℝ) :
    split b (a • x) = (a * (split b x).1,a • (split b x).2) := by
  apply Prod.ext
  · simp only [first,real_inner_smul_right]
  ext j
  simp only [next,PiLp.smul_apply,smul_eq_mul,real_inner_smul_right]

theorem add (x y : E) : split b (x+y) = split b x + split b y := by
  apply Prod.ext
  · simp only [first,inner_add_right,Prod.fst_add]
  ext j
  simp only [next,PiLp.add_apply,inner_add_right,Prod.snd_add]

theorem normal (s : ℝ) (x : E) :
    split b (s • b 0 + x) = (s + (split b x).1,(split b x).2) := by
  apply Prod.ext
  · simp [first,inner_add_right,real_inner_smul_right,b.norm_eq_one]
  ext j
  change (split b _).2 j = (split b _).2 j
  rw [next,next,inner_add_right,real_inner_smul_right,b.orthonormal.2 (Fin.succ_ne_zero j)]
  ring

end

include b in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dimension : Module.finrank ℝ E = n+1 := by
  simpa using BoxEstimator.card b

end Continuum.SectionCoordinates
