module

public import Continuum.SquareAverage
public import Continuum.RadialLog

/-!
# Calibrating the product of two scalar responses
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Continuum.SquareFTC Continuum.SquareAverage
namespace Continuum.SeparableResponse

def weight (z u : ℝ) := z/(1+u*z)
def model (z u v : ℝ) (b : ℂ) := (weight z u * weight z v) • b
def attenuation (z u v : ℝ) := ((1+u*z)*(1+v*z))⁻¹

variable {z : ℝ}

theorem positive (h : -1 < z) {u : ℝ} (a : u ∈ unit) : 0 < 1+u*z := by
  simpa only [mul_one] using RadialLog.denominator h (right_mem_Icc.mpr zero_le_one) a

theorem continuous (h : -1 < z) : ContinuousOn (weight z) unit :=
  continuousOn_const.div (by fun_prop) fun _ a => (positive h a).ne'

theorem regular (h : -1 < z) (b : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ => model z p.1 p.2 b) (unit ×ˢ unit) := by
  have a : ContinuousOn (fun p : ℝ × ℝ => weight z p.1) (unit ×ˢ unit) :=
    (continuous h).comp continuousOn_fst (fun _ h => h.1)
  have c : ContinuousOn (fun p : ℝ × ℝ => weight z p.2) (unit ×ˢ unit) :=
    (continuous h).comp continuousOn_snd (fun _ h => h.2)
  exact (a.mul c).smul continuousOn_const

theorem integral (h : -1 < z) : (∫ t in (0:ℝ)..1, weight z t) = Real.log (1+z) := by
  simpa only [mul_one,LogResolvent.ell,weight] using
    RadialLog.integral h (right_mem_Icc.mpr zero_le_one)

theorem average (h : -1 < z) (b : ℂ) :
    avg (fun p => model z p.1 p.2 b) = (Real.log (1+z))^2 • b := by
  simp only [avg,model,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,integral h,pow_two]

theorem product (z u v : ℝ) (b : ℂ) :
    model z u v b = (z^2:ℝ) • (attenuation z u v • b) := by
  rw [model,smul_smul]
  congr 1
  simp only [attenuation,weight,div_eq_mul_inv,mul_inv]
  ring

end Continuum.SeparableResponse
