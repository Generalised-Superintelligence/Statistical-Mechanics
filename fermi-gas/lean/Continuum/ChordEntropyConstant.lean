module

public import Continuum.ChordEntropy
public import Continuum.ChordEuler

/-!
# The scalar constant in the area coefficient

Subtracting the variance coefficient first makes the logarithmic cutoffs
cancel absolutely. The remaining Euler integral changes the convention
from that subtraction to the constant used in the paper.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.ShiftIntegral (coefficient)
open Continuum.SpectrumCount (domain)
namespace Continuum.ChordEntropy

def b (α : ℝ) := (1+α⁻¹)/6

def excessKernel (α x : ℝ) :=
  (1/π^2) * ((fourier α x-RenyiMean.value α)/sinh x -
    RenyiMean.value α * ((x/sinh x-1)/sinh x))

def paperKernel (α x : ℝ) :=
  (1/π^2) * (fourier α x / sinh x - RenyiMean.value α * exp (-2*x)/x)

def paperConstant (α : ℝ) := ∫ x in Ioi 0, paperKernel α x

theorem weight_eq (α : ℝ) : RenyiMean.value α = π^2 * b α := by
  unfold RenyiMean.value b
  ring

theorem kernel_relation (α : ℝ) {x : ℝ} (p : 0 < x) :
    paperKernel α x = excessKernel α x + b α * ChordEuler.kernel x := by
  have n : sinh x ≠ 0 := fun h => p.ne' (sinh_eq_zero.mp h)
  unfold paperKernel excessKernel ChordEuler.kernel
  rw [weight_eq]
  field_simp [n,p.ne',pi_ne_zero]
  ring

theorem excess_integrable {α : ℝ} (p : 0 < α) : IntegrableOn (excessKernel α) (Ioi 0) :=
  ((entropy_integral p).1.sub' (variance_integral.1.const_mul (RenyiMean.value α))).const_mul _

theorem paper_integrable {α : ℝ} (p : 0 < α) : IntegrableOn (paperKernel α) (Ioi 0) := by
  exact ((excess_integrable p).add (ChordEuler.integrable_kernel.const_mul (b α))).congr_fun
    (fun x h => (kernel_relation α h).symm) measurableSet_Ioi

theorem difference_integral {α : ℝ} (p : 0 < α) :
    coefficient domain ChordDensity.density (Renyi.entropy α) -
      (RenyiMean.value α : ℂ) *
      coefficient domain ChordDensity.density VarianceResolvent.variance =
        Complex.ofReal (∫ x in Ioi 0, excessKernel α x) := by
  unfold excessKernel
  rw [(entropy_integral p).2,variance_integral.2,← Complex.ofReal_mul,← Complex.ofReal_sub,
    integral_const_mul,integral_sub (entropy_integral p).1
      (variance_integral.1.const_mul (RenyiMean.value α)),integral_const_mul]
  congr 1
  ring

theorem difference {α : ℝ} (p : 0 < α) :
    coefficient domain ChordDensity.density (Renyi.entropy α) -
      (RenyiMean.value α : ℂ) *
      coefficient domain ChordDensity.density VarianceResolvent.variance =
      Complex.ofReal (paperConstant α - b α*(1+Real.eulerMascheroniConstant)) := by
  rw [difference_integral p,paperConstant]
  have h : (∫ x in Ioi (0:ℝ), paperKernel α x) =
      ∫ x in Ioi (0:ℝ), excessKernel α x + b α*ChordEuler.kernel x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x k => kernel_relation α k)
  rw [h,integral_add (excess_integrable p)
    (ChordEuler.integrable_kernel.const_mul (b α)),integral_const_mul,ChordEuler.integral_kernel]
  congr 1
  ring

theorem other_kernel {α x : ℝ} (p : 0 < α) (h : α ≠ 1) (w : 0 < x) :
    paperKernel α x = (1/(1-α)) *
      (α/(sinh x)^2 - 1/(sinh x*sinh (x/α)) -
        (1-α^2)/(6*α)*exp (-2*x))/x := by
  have n : sinh x ≠ 0 := fun h => w.ne' (sinh_eq_zero.mp h)
  have m : sinh (x/α) ≠ 0 := fun z => (div_ne_zero w.ne' p.ne') (sinh_eq_zero.mp z)
  unfold paperKernel fourier RenyiMean.value
  rw [ite_eq_right h]
  field_simp [w.ne',p.ne',pi_ne_zero,n,m,sub_ne_zero.mpr h.symm]
  ring

theorem one_kernel {x : ℝ} (w : 0 < x) :
    paperKernel 1 x = (x*cosh x-sinh x)/(x*(sinh x)^3) -
      (1/3)*exp (-2*x)/x := by
  have n : sinh x ≠ 0 := fun h => w.ne' (sinh_eq_zero.mp h)
  unfold paperKernel fourier RenyiMean.value
  rw [ite_eq_left rfl,inv_one]
  field_simp [w.ne',pi_ne_zero,n]
  ring

theorem paper_constant_other {α : ℝ} (p : 0 < α) (h : α ≠ 1) :
    let f := fun x : ℝ => (1/(1-α)) *
      (α/(sinh x)^2 - 1/(sinh x*sinh (x/α)) -
        (1-α^2)/(6*α)*exp (-2*x))/x
    IntegrableOn f (Ioi 0) ∧ paperConstant α = ∫ x in Ioi 0, f x := by
  exact ⟨(paper_integrable p).congr_fun (fun _ k => other_kernel p h k) measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (fun x k => other_kernel p h k)⟩

theorem paper_constant_one :
    let f := fun x : ℝ => (x*cosh x-sinh x)/(x*(sinh x)^3) -
      (1/3)*exp (-2*x)/x
    IntegrableOn f (Ioi 0) ∧ paperConstant 1 = ∫ x in Ioi 0, f x := by
  exact ⟨(paper_integrable zero_lt_one).congr_fun (fun _ k => one_kernel k) measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (fun x k => one_kernel k)⟩

#print axioms difference
#print axioms paper_constant_other
#print axioms paper_constant_one

end Continuum.ChordEntropy
