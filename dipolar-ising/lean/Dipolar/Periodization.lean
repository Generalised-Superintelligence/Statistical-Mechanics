module

public import Dipolar.Wave

/-!
# Positive overlap formula for both line kernels

The ordinary transverse sum uses a periodized pulse at shift zero.
The alternating transverse sum uses a shift by half a period. After
multiplication by the original pulse and integration, the Fourier
coefficients enter through their modulus squares.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped FourierTransform ComplexConjugate
open Dipolar.Wave
namespace Dipolar.Periodization

def shift (alt : Bool) : ℝ := if alt then 1/2 else 0
def mode (alt : Bool) (j : ℤ) : ℝ := if alt then (-1:ℝ)^j else 1

/-- n is the longitudinal separation. The transverse sum is over all integers. -/
def kernel (alt : Bool) (n : ℝ) := ∑' j : ℤ, mode alt j * coefficient n j

def overlap (alt : Bool) (n x : ℝ) :=
  (∑' j : ℤ, pulse n (x + shift alt + j)) * pulse n x

def character (j : ℤ) (x : ℝ) : ℂ := fourier j (x : UnitAddCircle)

theorem character_eq (j : ℤ) (x : ℝ) :
    character j x = Complex.exp (((2*π*x*j:ℝ):ℂ) * Complex.I) := by
  rw [character,fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem character_norm (j : ℤ) (x : ℝ) : ‖character j x‖ = 1 := by
  rw [character_eq,Complex.norm_exp_ofReal_mul_I]

theorem character_shift (alt : Bool) (j : ℤ) (x : ℝ) :
    character j (x + shift alt) = mode alt j * character j x := by
  rw [character_eq,character_eq]
  cases alt
  · simp [shift,mode]
  · simp only [shift,mode,ite_true,Complex.ofReal_zpow,Complex.ofReal_neg,Complex.ofReal_one]
    rw [← Complex.exp_pi_mul_I,← Complex.exp_int_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem reflected (n : ℝ) (j : ℤ) :
    (∫ x, character j x * wave n x) = conj (𝓕 (wave n) j) := by
  rw [Real.fourier_real_eq_integral_exp_smul,← integral_conj]
  congr 1
  ext1 x
  rw [smul_eq_mul,map_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,wave,Complex.conj_ofReal,character_eq]
  congr 2
  push_cast
  ring

def term (alt : Bool) (n : ℝ) (j : ℤ) (x : ℝ) :=
  (𝓕 (wave n) j * character j (x + shift alt)) * wave n x

theorem term_norm (alt : Bool) (n : ℝ) (j : ℤ) (x : ℝ) :
    ‖term alt n j x‖ = ‖𝓕 (wave n) j‖ * pulse n x := by
  rw [term,norm_mul,norm_mul,character_norm,mul_one,show wave n x = (pulse n x:ℂ) from rfl,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (pulse_nonneg n x)]

variable {n : ℝ}

theorem term_integrable (alt : Bool) (hn : 0 < n) (j : ℤ) :
    Integrable (term alt n j) := by
  have h : Continuous (term alt n j) := by
    have hc : Continuous (character j) := by
      simp_rw [funext (character_eq j)]
      fun_prop
    exact (continuous_const.mul (hc.comp (continuous_id.add continuous_const))).mul
      (continuous_wave _)
  exact ((pulse_integrable hn).const_mul ‖𝓕 (wave n) j‖).mono' h.aestronglyMeasurable
    (Eventually.of_forall fun x => (term_norm _ _ _ x).le)

theorem term_integral (alt : Bool) (hn : 0 < n) (j : ℤ) :
    (∫ x, term alt n j x) = ((scale * (mode alt j * coefficient n j) : ℝ) : ℂ) := by
  have eq (x) : term alt n j x =
      (mode alt j * 𝓕 (wave n) j) * (character j x * wave n x) := by
    rw [term,character_shift]
    ring
  simp_rw [eq]
  rw [integral_const_mul,reflected,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,modulus hn]
  push_cast
  ring

theorem series (alt : Bool) (hn : 0 < n) (x : ℝ) :
    (overlap alt n x : ℂ) = ∑' j, term alt n j x := by
  unfold overlap term character
  rw [Complex.ofReal_mul,Complex.ofReal_tsum,tsum_mul_right]
  exact congrArg (fun z => z * wave n x) (poisson hn (x+shift alt))

theorem overlap_integrable (alt : Bool) (hn : 0 < n) : Integrable (overlap alt n) := by
  have meas : Measurable (overlap alt n) :=
    (Measurable.tsum fun j => (continuous_pulse n).measurable.comp
      ((measurable_id.add_const _).add_const _)).mul (continuous_pulse n).measurable
  refine ((pulse_integrable hn).const_mul (∑' j : ℤ, ‖𝓕 (wave n) j‖)).mono'
    meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [← Complex.norm_real,series alt hn]
  have h : Summable (fun j : ℤ => ‖term alt n j x‖) := by
    simp_rw [term_norm]
    exact (fourier_sum hn).norm.mul_right _
  refine (norm_tsum_le_tsum_norm h).trans_eq ?_
  simp_rw [term_norm,tsum_mul_right]

theorem kernel_eq (alt : Bool) (hn : 0 < n) :
    (∫ x, overlap alt n x) = scale * kernel alt n := by
  have s : Summable (fun j : ℤ => ∫ x, ‖term alt n j x‖) := by
    simp_rw [term_norm,integral_const_mul]
    exact (fourier_sum hn).norm.mul_right _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [series alt hn]
  rw [← integral_tsum_of_summable_integral_norm (term_integrable alt hn) s]
  simp_rw [term_integral alt hn]
  rw [← Complex.ofReal_tsum,tsum_mul_left]
  rfl

end Dipolar.Periodization
