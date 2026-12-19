module

public import Lattice.EdgeGap

/-!
# The exact scalar variance constant in the unit-cutoff convention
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
open Lattice.EdgeGap (radius radius_pos)
open Lattice.EdgeExchange (mix)
open Lattice.PulseConstant (constant)
namespace Lattice.EdgeVariance

variable {x : ℝ}

theorem point (hx : 0 < x) (n : x ≠ 1) :
    (∫ t in Ioi (0:ℝ), mix t x) =
      density (value variance) 1 x + Continuum.AngleTerm.piece radius x/radius := by
  rw [EdgeExchange.whole,EdgeGap.gap hx,density,PulseIntegral.residual,Continuum.AngleTerm.piece,
    abs_of_pos hx]
  have p := radius_pos
  rcases lt_or_ge 1 x with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]
    field_simp
    ring
  · rw [ite_eq_right h.not_gt,ite_eq_left (lt_of_le_of_ne h n)]
    field_simp
    ring

theorem integrable : IntegrableOn (Continuum.AngleTerm.piece radius) (Ioi 0) := by
  have p : radius ∈ Icc (0:ℝ) 1 := by
    refine ⟨radius_pos.le,inv_le_one_of_one_le₀ ?_⟩
    unfold scale
    linarith [pi_gt_three]
  have j : Measurable (fun t : ℝ => if t < 1 then t*radius else 0) :=
    Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  refine (integrable_inv_one_add_sq.integrableOn.const_mul (2:ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold Continuum.AngleTerm.piece rise;fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact Continuum.AngleTerm.uniform p ht

theorem finite :
    total (value variance) 1 + finitePart (rise radius) radius/radius = 1 := by
  obtain ⟨_,_,h⟩ := PulseBounds.variance_model
  have s := EdgeExchange.swap
  have w : (fun x => ∫ t in Ioi (0:ℝ), mix t x) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => density (value variance) 1 x + Continuum.AngleTerm.piece radius x/radius) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae
      (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff])] with x hx n
    exact point hx n
  rw [integral_congr_ae w,
    integral_add (PulseIntegral.integrable h).integrableOn (integrable.div_const _),integral_div] at s
  rw [Continuum.RayDeficit.finitePart_eq_strict_cutoff]
  exact s

theorem evaluate :
    total (value variance) 1 = eulerMascheroniConstant-log (2*π) := by
  have j := finite
  rw [Continuum.ExponentialChord.formula radius_pos.le,Continuum.ExponentialChord.constant,
    mul_div_cancel_left₀ _ radius_pos.ne',EdgeGap.radius,log_inv,EdgeWindow.scale] at j
  linarith

theorem formula : constant variance = (1+eulerMascheroniConstant)/π^2 := by
  rw [PulseConstant.constant,WarmBoundary.U_variance]
  norm_num
  rw [evaluate]
  ring

#print axioms formula

end Lattice.EdgeVariance
