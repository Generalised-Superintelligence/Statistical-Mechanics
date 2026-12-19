module

public import Lattice.EdgeExchange

/-!
# A Fourier representation of the scalar variance profile
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped Classical
open Continuum.ChordEuler (logDensity unitKernel)
open Continuum.SinhWindow (weight)
open Continuum.ExponentialChord (rise)
open Continuum.RayDeficit (finitePart centered)
open Lattice.PulseKernel (value)
open Lattice.PulseLine (phi)
open Lattice.PulseIntegral (density total)
open Lattice.LayerTransfer (variance)
open Continuum.ChordEuler (integrable_unitKernel integral_unitKernel kernel_rescale)
open Continuum.AbsoluteCosine (test)
open Lattice.EdgeWindow (diff scale positive)
namespace Lattice.EdgeGap

variable {t x : ℝ}

def radius := scale⁻¹

theorem radius_pos : 0 < radius := inv_pos.mpr positive

theorem spectrum (x : ℝ) :
    phi (value variance) x = ∫ t : ℝ, weight (π*t)*test x 0 t := by
  have e (s : ℝ) : FlowLogistic.p s =
      Continuum.ThresholdOverlap.survival Continuum.LogisticLaw.law 1 s := by
    rw [PulseKernel.logistic,Continuum.LogisticLaw.tail]
  unfold phi
  simp_rw [PulseKernel.variance,e]
  rw [Continuum.ThresholdOverlap.dual,Continuum.RayFormula.gap]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
  simp only [one_mul,Continuum.LogisticWindow.multiplier ht,test,zero_pow (by decide : 2 ≠ 0),
    zero_add,mul_div_assoc]

theorem integrable (x : ℝ) : Integrable (fun t => weight (π*t)*test x 0 t) := by
  refine (Continuum.AbsoluteCosine.integrable x 0).mono
    (Measurable.aestronglyMeasurable (by unfold weight test; fun_prop)) (ae_of_all _ ?_)
  intro t
  have u := Continuum.SinhWindow.range (π*t)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg u.1]
  exact mul_le_of_le_one_left (abs_nonneg _) u.2

theorem subtract (x t : ℝ) :
    diff t * test x 0 t =
      weight (π*t)*test x 0 t - test x 0 t + test x radius t := by
  by_cases h : t = 0
  · simp [h,test]
  have m := positive
  have k := radius_pos
  have j : 1+(scale*t)^2 = scale^2*(radius^2+t^2) := by
    unfold radius
    field_simp
  rw [EdgeWindow.diff,j]
  unfold test
  rw [zero_pow (by decide : 2 ≠ 0),zero_add]
  have l : scale^2*radius^2 = 1 := by unfold radius;field_simp
  field_simp
  grind

theorem gap (hx : 0 < x) :
    (∫ t : ℝ, diff t * test x 0 t) =
      phi (value variance) x - x + rise radius x/radius := by
  simp_rw [subtract]
  have m : Integrable (fun t => weight (π*t)*test x 0 t-test x 0 t) :=
    (integrable x).sub (Continuum.AbsoluteCosine.integrable x 0)
  rw [integral_add m
    (Continuum.AbsoluteCosine.integrable x radius),
    integral_sub (integrable x) (Continuum.AbsoluteCosine.integrable x 0),← spectrum,
    Continuum.AbsoluteCosine.formula,Continuum.AbsoluteCosine.regularized x radius_pos,
    abs_of_pos hx]
  rfl

end Lattice.EdgeGap
