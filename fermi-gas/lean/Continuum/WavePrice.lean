module

public import Continuum.FlatPhase

/-!
# A common bound for the three scalar weights and their reciprocals
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.Band (Window Dom)
open Continuum.PlaneRows (plane fourier projection)
open Continuum.ZeroExtension (pad)
open Continuum.CountKernel (unitMass)
open Continuum.FourierContraction (extend)
open Continuum.SquareFTC (unit)
open Continuum.RealResolvent (price)
open Continuum.WaveComparison (factor primary secondary)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WaveMask (pencil potential)
open Continuum.WaveResponse (deformed forward)
open Continuum.FlatPhase (amplitude)
open Continuum.SeparableResponse (attenuation)
open Continuum.SignedDuality (spec)
open Continuum.TraceDefect (Cross)
namespace Continuum.WavePrice

variable {z u v : ℝ}

def logWeight (z u : ℝ) := Real.log (1+u*z)

theorem positive (h : -1 < z) : 0 < price z := zero_lt_one.trans_le (LogResolvent.unit h)

theorem parameter (h : -1 < z) : |z| ≤ price z := by
  have e : 0 < 1+z := by linarith
  unfold price
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

theorem inverse (h : -1 < z) : (PencilBound.lower z)⁻¹ ≤ price z := by
  by_cases u : 0 ≤ z
  · rw [PencilBound.lower,min_eq_left u,add_zero,inv_one]
    exact LogResolvent.unit h
  rw [PencilBound.lower,min_eq_right (le_of_not_ge u),price]
  exact le_add_of_nonneg_left (by positivity)

theorem reciprocal (h : -1 < z) (a : u ∈ unit) : (1+u*z)⁻¹ ≤ price z := by
  refine le_trans (inv_anti₀ (PencilBound.positive h) ?_) (inverse h)
  rw [PencilBound.lower,add_le_add_iff_left]
  rcases le_total 0 z with e|e
  · exact (min_le_left _ _).trans (mul_nonneg a.1 e)
  exact (min_le_right _ _).trans (le_mul_of_le_one_left e a.2)

theorem direct (h : -1 < z) (a : u ∈ unit) : 1+u*z ≤ price z := by
  have e : 0 < 1+z := by linarith
  rw [price]
  exact (add_le_add_right ((le_abs_self (u*z)).trans (by
    rw [abs_mul,abs_of_nonneg a.1]; exact mul_le_of_le_one_left (abs_nonneg z) a.2)) _).trans
      (le_add_of_nonneg_right (by positivity))

theorem log_bound (h : -1 < z) (a : u ∈ unit) :
    |logWeight z u| ≤ Real.log (price z) := by
  have e := SeparableResponse.positive h a
  refine abs_le.mpr ⟨neg_le.mp ?_,Real.log_le_log e (direct h a)⟩
  rw [logWeight,← Real.log_inv]
  exact Real.log_le_log (by positivity) (reciprocal h a)

theorem cost (h : -1 < z) : Real.exp (Real.log (price z)/2) ≤ price z := by
  have e := Real.log_nonneg (LogResolvent.unit h)
  exact (Real.exp_le_exp.mpr (half_le_self e)).trans (Real.exp_log (positive h)).le

theorem scalar (h : -1 < z) (a : u ∈ unit) :
    amplitude (logWeight z u) ^ 2 = (1+u*z)⁻¹ := by
  rw [amplitude,pow_two,← Real.exp_add,add_halves,Real.exp_neg,logWeight,
    Real.exp_log (SeparableResponse.positive h a)]

theorem identity (h : -1 < z) (a : u ∈ unit) (b : v ∈ unit) :
    factor z u v = ((amplitude (logWeight z u)*amplitude (logWeight z v) : ℝ) : ℂ) := by
  unfold factor
  have e : attenuation z u v = (amplitude (logWeight z u)*amplitude (logWeight z v))^2 := by
    rw [mul_pow,scalar h a,scalar h b,attenuation,mul_inv]
  rw [e,Real.sqrt_sq (by unfold amplitude; positivity)]

theorem norm (h : -1 < z) (a : u ∈ unit) (b : v ∈ unit) :
    ‖factor z u v‖ ≤ price z := by
  have e := positive h
  have t := SeparableResponse.positive h b
  rw [identity h a b,Complex.norm_real,Real.norm_of_nonneg (by unfold amplitude; positivity)]
  refine (sq_le_sq₀ (by unfold amplitude; positivity) e.le).mp ?_
  rw [mul_pow,scalar h a,scalar h b,pow_two]
  exact mul_le_mul (reciprocal h a) (reciprocal h b) (by positivity) e.le

end Continuum.WavePrice
