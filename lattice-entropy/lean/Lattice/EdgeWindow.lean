module

public import Lattice.EdgeEuler

/-!
# Exact integral of the thermal multiplier relative to the Cauchy law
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
namespace Lattice.EdgeWindow

variable {t : ℝ}

def scale := 2*π
def diff (t : ℝ) := weight (π*t)-(1+(scale*t)^2)⁻¹
def scaled (u : ℝ) := unitKernel u + EdgeEuler.delta u

theorem positive : 0 < scale := by unfold scale; positivity

theorem measurable : Measurable diff := by unfold diff weight; fun_prop

theorem even (t : ℝ) : diff (-t) = diff t := by
  rw [diff,diff,mul_neg,mul_neg,Continuum.SinhWindow.even,neg_sq]

theorem norm (t : ℝ) : |diff t| ≤ 1 := by
  have h := Continuum.SinhWindow.range (π*t)
  have u : (1+(scale*t)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (sq_nonneg _))
  unfold diff
  have p : 0 ≤ (1+(scale*t)^2)⁻¹ := by positivity
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem scaled_integrable : IntegrableOn scaled (Ioi 0) :=
  integrable_unitKernel.add EdgeEuler.integrable

theorem unit : (∫ u in Ioi (0:ℝ), scaled u) = 1 := by
  unfold scaled
  rw [integral_add integrable_unitKernel EdgeEuler.integrable,integral_unitKernel,
    EdgeEuler.integral_delta]
  ring

theorem relation (ht : 0 < t) : diff t / t = scale * scaled (scale*t) := by
  have h := kernel_rescale (mul_pos pi_pos ht)
  unfold Continuum.ChordEuler.kernel at h
  have s : scale*t = 2*(π*t) := by unfold scale;ring
  rw [scaled,mul_add,show scale*unitKernel (scale*t) = π*(2*unitKernel (2*(π*t))) by
    rw [s,scale];ring,← h,EdgeEuler.delta,s]
  unfold diff weight scale
  rw [show (2*π)*t = 2*(π*t) by ring,show -2*(π*t) = -(2*(π*t)) by ring]
  have u : sinh (π*t) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  field_simp
  ring

theorem integrable : IntegrableOn (fun t => diff t/t) (Ioi 0) := by
  have h := scaled_integrable
  rw [← mul_zero scale,← integrableOn_Ioi_comp_mul_left_iff _ _ positive] at h
  exact IntegrableOn.congr_fun (h.const_mul scale) (fun _ ht => (relation ht).symm) measurableSet_Ioi

theorem integral : (∫ t in Ioi (0:ℝ), diff t/t) = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => relation ht),
    integral_const_mul,integral_comp_mul_left_Ioi scaled 0 positive,mul_zero,smul_eq_mul,
    unit,mul_one,mul_inv_cancel₀ positive.ne']

#print axioms integral

end Lattice.EdgeWindow
