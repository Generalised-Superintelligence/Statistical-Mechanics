module

public import Continuum.WeightExpansion
public import Continuum.RadialLog
public import Continuum.LogPotential

/-!
# Spectral evaluation of the logarithmic potential
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res affine line regular cont)
open Continuum.LogPotential (potential gradient)
open Continuum.PencilBound (Effect lower)
open Continuum.LogResolvent (ell)
namespace Continuum.LogSpectrum

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {F G : (H →L[ℂ] H) →L[ℂ] ℂ}

variable {z : ℝ}

def total (s : Spectrum A) (z : ℝ) := ∑' i, ell z (s.level i)

theorem interval (p : Effect A) (h : -1 < z) :
    IntervalIntegrable (fun t : ℝ => res (t • (z • A))) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact regular (p := fun t : ℝ => t • (z • A)) (by fun_prop)
    fun _ ht => RadialLog.unit_path p h ht

theorem component (s : Spectrum A) (p : Effect A) (h : -1 < z) (i : s.I) :
    z • TraceWeight.term s i (∫ t in (0:ℝ)..1, res (t • (z • A))) =
      Complex.ofReal (ell z (s.level i)) := by
  rw [← (TraceWeight.term s i).intervalIntegral_comp_comm (interval p h),
    ← intervalIntegral.integral_smul,← RadialLog.integral h (RadialLog.level s p i),
    ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  dsimp only
  rw [TraceWeight.term,smul_apply,comp_apply,apply_apply,innerSL_apply_apply,
    RadialLog.eigen s p h ht,inner_smul_right,inner_self_eq_norm_sq_to_K,
    s.basis.orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one,smul_eq_mul,
    ← Complex.coe_smul,smul_eq_mul,← mul_assoc,Complex.ofReal_div,div_eq_mul_inv,
    Complex.ofReal_mul]

theorem formula (s : Spectrum A) (a : Represents A F) (p : Effect A) (h : -1 < z) :
    potential (z • A) (z • F) = Complex.ofReal (total s z) := by
  rw [TraceWeight.unique a (WeightExpansion.represents s),potential,
    (z • pair s).intervalIntegral_comp_comm (interval p h),smul_apply,total,
    Complex.ofReal_tsum]
  let U := ∫ t in (0:ℝ)..1, res (t • (z • A))
  have d := ((TraceWeight.converges s).mapL (ContinuousLinearMap.apply ℂ ℂ U)).const_smul z
  exact HasSum.tsum_eq (f := fun i => Complex.ofReal (ell z (s.level i)))
    (d.congr_fun fun i => (component s p h i).symm) |>.symm

end Continuum.LogSpectrum
