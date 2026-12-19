module

public import Lattice.PulseIntegral

/-!
# Linearity of the finite part and the exact entropy correction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
namespace Lattice.PulseConstant

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}

/-- The coefficient c_f, with the cutoff at 1 used in the paper. -/
def constant (f : ℝ → ℝ) :=
  (WarmU.U f 0 1 * (1 + log (2*π)) + total (value f) (WarmU.U f 0 1)) / π^2

def correction (α : ℝ) := total (remainder α) 0

theorem diff (hα : 0 < α) (x : ℝ) :
    phi (remainder α) x =
      phi (value (entropy α)) x - weight α * phi (value LayerTransfer.variance) x := by
  obtain ⟨_,_,h⟩ := PulseBounds.entropy_model hα
  obtain ⟨_,_,v⟩ := PulseBounds.variance_model
  simp only [phi,PulseKernel.remainder,integral_sub (PulseLine.integrable h x)
    ((PulseLine.integrable v x).const_mul (weight α)),integral_const_mul]

theorem subtracted (hα : 0 < α) (x : ℝ) :
    density (remainder α) 0 x = density (value (entropy α)) (weight α) x -
      weight α * density (value LayerTransfer.variance) 1 x := by
  simp only [density,PulseIntegral.residual,diff hα]
  split <;> ring

theorem total_difference (hα : 0 < α) :
    correction α = total (value (entropy α)) (weight α) -
      weight α * total (value LayerTransfer.variance) 1 := by
  obtain ⟨_,_,h⟩ := PulseBounds.entropy_model hα
  obtain ⟨_,_,v⟩ := PulseBounds.variance_model
  unfold correction total
  simp_rw [subtracted hα]
  rw [integral_sub (PulseIntegral.integrable h).integrableOn
    ((PulseIntegral.integrable v).integrableOn.const_mul _),integral_const_mul]

theorem identity (hα : 0 < α) :
    correction α = π^2 * (constant (entropy α) - weight α * constant LayerTransfer.variance) := by
  rw [constant,constant,Pulse.ends hα,WarmBoundary.U_variance,total_difference hα]
  norm_num
  field_simp
  ring

#print axioms identity

end Lattice.PulseConstant
