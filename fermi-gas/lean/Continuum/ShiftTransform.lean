module

public import Continuum.ResolventDerivative

/-!
# The holomorphic transform of an endpoint-controlled spectral shift
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole (line re im)
open Continuum.LogisticResolvent (den R scale slope)
open Continuum.LogisticTransform (ray path)
open Continuum.ResolventWeight (weight loss)
open Continuum.ResolventDerivative (D)
namespace Continuum.ShiftTransform

def G (μ : Measure ℝ) (g : ℝ → ℂ) (z : ℂ) :=
  ∫ t, LogisticResolvent.slope z t * g t ∂μ

structure Shift (μ : Measure ℝ) (g : ℝ → ℂ) (q M : ℝ) : Prop where
  order : q ∈ Ioo (0:ℝ) 1
  supported : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1
  measurable : Measurable g
  weighted : Integrable (fun t => weight q t * ‖g t‖) μ
  mass : (∫ t, weight q t * ‖g t‖ ∂μ) ≤ M

variable {μ : Measure ℝ} {g : ℝ → ℂ} {q w M : ℝ}
variable {z : ℂ}

theorem finite (e : Shift μ g q M) : Integrable g μ := by
  refine e.weighted.mono' e.measurable.aestronglyMeasurable ?_
  filter_upwards [e.supported] with t k
  have v : t*(1-t) ≤ 1 := (mul_le_of_le_one_right k.1.le
    (sub_le_self _ k.1.le)).trans k.2.le
  have h : 1 ≤ weight q t := by
    exact (Real.rpow_zero _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge (ResolventWeight.both k) v (sub_nonpos.mpr e.order.2.le))
  exact le_mul_of_one_le_left (norm_nonneg _) h

theorem majorant (e : Shift μ g q M) (a : |z.im| ≤ w) (p : w < Real.pi) :
    ∀ᵐ t ∂μ, ‖LogisticResolvent.slope z t * g t‖ ≤
      loss w * Real.exp (q*|z.re|) * (weight q t * ‖g t‖) := by
  filter_upwards [e.supported] with t k
  rw [norm_mul,← mul_assoc, mul_assoc (loss w)]
  exact mul_le_mul_of_nonneg_right (ResolventWeight.bound k a p
    (Ioo_subset_Icc_self e.order)) (norm_nonneg _)

theorem integrable (e : Shift μ g q M) (a : |z.im| < Real.pi) :
    Integrable (fun t => LogisticResolvent.slope z t * g t) μ :=
  (e.weighted.const_mul _).mono'
    ((ResolventDerivative.measurable z).mul e.measurable).aestronglyMeasurable (majorant e le_rfl a)

theorem bound (e : Shift μ g q M) (a : |z.im| ≤ w) (p : w < Real.pi) :
    ‖G μ g z‖ ≤ loss w * M * Real.exp (q*|z.re|) := by
  refine (norm_integral_le_of_norm_le (e.weighted.const_mul _) (majorant e a p)).trans ?_
  rw [integral_const_mul,mul_right_comm (loss w) M]
  exact mul_le_mul_of_nonneg_left e.mass (by unfold loss; positivity)

theorem holomorphic (e : Shift μ g q M) (p : |z.im| < Real.pi) :
    DifferentiableAt ℂ (G μ g) z := by
  obtain ⟨U,k,C,b⟩ := ResolventDerivative.local_bound p
  have v : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖D s t * g t‖ ≤ C * ‖g t‖ := by
    filter_upwards [e.supported] with t h
    intro s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((b s hs).2 _ (Ioo_subset_Icc_self h)) (norm_nonneg _)
  have f : ∀ᵐ t ∂μ, ∀ s ∈ U,
      HasDerivAt (fun r => LogisticResolvent.slope r t * g t) (D s t * g t) s := by
    filter_upwards [e.supported] with t h
    exact fun s hs => (ResolventDerivative.derivative (b s hs).1
      (Ioo_subset_Icc_self h)).mul_const _
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => LogisticResolvent.slope s t * g t) (F' := fun s t => D s t * g t) k
    (Eventually.of_forall (fun s =>
      ((ResolventDerivative.measurable s).mul e.measurable).aestronglyMeasurable))
    (integrable e p) ((ResolventDerivative.measurable_D z).mul e.measurable).aestronglyMeasurable
    v ((finite e).norm.const_mul _) f
  exact r.2.differentiableAt

end Continuum.ShiftTransform
