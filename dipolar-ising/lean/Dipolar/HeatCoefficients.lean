module

public import Dipolar.HeatRetained
public import Dipolar.MixedBudget

/-!
# Truncated inverse-cube weights and a rigorous bound on the discarded mass
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.GaussianDual (g total)
open MeasureTheory
open Dipolar.SecondPolynomial (X)
open Dipolar.StripeContact (drop)
open Dipolar.PlaneKernel (density density_nn)
open Dipolar.TriangleSymbol (mixed)
open Set (Ioi Ioc)
open Dipolar.HeatDifference (D)
open Dipolar.FourierSquare (difference dipole)
open Dipolar.PlaneKernel (Site radiusSq interaction)
open Dipolar.HeatRetained (kernel kept)
open Dipolar.MixedBudget (Weights)
namespace Dipolar.HeatCoefficients

def radial (i j : ℕ) (t : ℝ) := density t * exp (-(radiusSq (i,j)*t))
def exactWeight (T : ℝ) (i j : ℕ) := 2 * ∫ t in Ioi T, radial i j t
def discount (T : ℝ) := 151/100*T*√T
def weight (T : ℝ) (i j : ℕ) := max 0 (2 * interaction (i,j) - discount T)
def square (T : ℝ) (N : ℕ) : Weights := ⟨N,N,weight T,0⟩

variable {T : ℝ} {i j : ℕ}

theorem nn (T : ℝ) (i j : ℕ) : 0 ≤ weight T i j := le_max_left ..

theorem upper (a : 0 ≤ T) (i j : ℕ) : weight T i j ≤ 2 * interaction (i,j) := by
  apply max_le (mul_nonneg (by norm_num) (PlaneKernel.nonnegative _))
  exact sub_le_self _ (by unfold discount;positivity)

theorem finite (p : 0 < i) (j : ℕ) : IntegrableOn (radial i j) (Ioi 0) :=
  PlaneKernel.radial_int (by simp [p.ne'])

theorem total (p : 0 < i) (j : ℕ) : (∫ t in Ioi 0, radial i j t) = interaction (i,j) :=
  PlaneKernel.radial_eq (by simp [p.ne'])

theorem positive {t : ℝ} (a : 0 < t) (i j : ℕ) : 0 ≤ radial i j t :=
  mul_nonneg (density_nn a) (exp_pos _).le

theorem bound (a : 0 < T) : 2 * (∫ t in Ioc 0 T, density t) ≤ discount T := by
  have b : 177/100 < √π := Real.lt_sqrt_of_sq_lt (by linarith only [pi_gt_d4])
  simp_rw [HeatRetained.measure,integral_div,integral_const_mul,Real.sqrt_eq_rpow]
  rw [← intervalIntegral.integral_of_le a.le,integral_rpow (.inl (by norm_num)),
    zero_rpow (by norm_num : (1/2:ℝ)+1 ≠ 0),Real.rpow_add a,Real.rpow_one,← sqrt_eq_rpow,
    ← sqrt_eq_rpow,sub_zero,discount]
  field_simp
  linarith only [b]

theorem discarded (a : 0 < T) (p : 0 < i) (j : ℕ) :
    2 * (∫ t in Ioc 0 T, radial i j t) ≤ discount T := by
  have v : Continuous density := by
    simp_rw [show density = fun t => 2 * √t / √π by funext;apply HeatRetained.measure]
    fun_prop
  refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((finite p j).mono_set Set.Ioc_subset_Ioi_self) (v.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    measurableSet_Ioc ?_) (by norm_num : (0:ℝ) ≤ 2)) (bound a)
  intro t e
  have b := density_nn e.1
  apply mul_le_of_le_one_right b
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by unfold radiusSq;positivity) e.1.le))

theorem covered (a : 0 < T) (p : 0 < i) (j : ℕ) : weight T i j ≤ exactWeight T i j := by
  rw [weight,exactWeight]
  refine max_le (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi
    (fun _ e => positive (a.trans e) i j))) ?_
  have d := total p j
  rw [HeatRetained.split a.le (finite p j)] at d
  linarith only [d,discarded a p j]

theorem product (i j : ℕ) (t : ℝ) :
    radial i j t = density t * (g t i * g t j) := by
  simp only [radial,g,radiusSq,neg_mul,add_mul,neg_add,exp_add]

end Dipolar.HeatCoefficients
