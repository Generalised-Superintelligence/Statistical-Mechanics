module

public import Lattice.PulseLine

/-!
# Absolute convergence of the subtracted scalar integral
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
namespace Lattice.PulseIntegral

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}

def residual (F : ℝ → ℝ → ℝ) (w x : ℝ) :=
  phi F x - if 1 < |x| then w * |x| else 0

def density (F : ℝ → ℝ → ℝ) (w x : ℝ) := residual F w x / x^2

def total (F : ℝ → ℝ → ℝ) (w : ℝ) := ∫ x in Ioi (0:ℝ), density F w x

def majorant (A M x : ℝ) := A*(1+M^2)*(1+x^2)⁻¹

theorem majorant_integrable (A M : ℝ) : Integrable (majorant A M) :=
  integrable_inv_one_add_sq.const_mul _

/-- One majorant works for every slope of magnitude at most M. -/
theorem dominate {A M z : ℝ} (a : 0 ≤ A) (_b : 0 ≤ M) (u : |z| ≤ A)
    (v : M * |x| ≤ 1 → |z| ≤ A*M^2*x^2) : |z / x^2| ≤ majorant A M x := by
  have p : |z| ≤ A*M^2*x^2 := by
    rcases le_total (M*|x|) 1 with h|h
    · exact v h
    · have j : 1 ≤ (M*|x|)^2 := one_le_pow₀ h
      rw [mul_pow,sq_abs] at j
      exact u.trans (by rw [mul_assoc]; exact le_mul_of_one_le_right a j)
  rw [abs_div,abs_of_nonneg (sq_nonneg x),majorant,← div_eq_mul_inv]
  rcases eq_or_ne x 0 with rfl|e
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero]
    positivity
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero e) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg x)]

theorem local_bound (h : Model F w q K) (r : |x| ≤ 1) :
    |residual F w x| ≤ K*mass q*x^2 := by
  simpa only [residual,ite_eq_right (not_lt.mpr r),sub_zero] using PulseLine.small h r

theorem global_bound (h : Model F w q K) (x : ℝ) :
    |residual F w x| ≤ 2*K*mass q := by
  rcases lt_or_ge 1 |x| with r|r
  · simpa only [residual,ite_eq_left r] using PulseLine.large h x
  have p : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
  have a := mul_nonneg h.nonneg (mass_nonneg q)
  exact (local_bound h r).trans (by nlinarith)

theorem measurable (h : Model F w q K) : Measurable (density F w) := by
  have g : Measurable (fun x : ℝ => if 1 < |x| then w * |x| else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (show Measurable (fun x : ℝ => |x|) by fun_prop))
      (by fun_prop) measurable_const
  exact ((PulseLine.measurable h).sub g).div (by fun_prop)

theorem integrable (h : Model F w q K) : Integrable (density F w) := by
  refine (majorant_integrable (2*K*mass q) 1).mono' (measurable h).aestronglyMeasurable
    (ae_of_all _ ?_)
  intro x
  have p := h.nonneg
  have b := mass_nonneg q
  rw [Real.norm_eq_abs,density]
  apply dominate (by positivity) zero_le_one (global_bound h x)
  intro u
  rw [one_mul] at u
  exact (local_bound h u).trans (by nlinarith [mul_nonneg (mul_nonneg p b) (sq_nonneg x)])

theorem even (h : Model F w q K) (x : ℝ) : density F w (-x) = density F w x := by
  simp only [density,residual,PulseLine.even h,abs_neg,neg_sq]

theorem both (h : Model F w q K) : (∫ x : ℝ, density F w x) = 2 * total F w := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (integrable h),compl_Ioi]
  have u := integral_comp_neg_Ioi 0 (density F w)
  simp_rw [even h,neg_zero] at u
  rw [← u,total,two_mul]

end Lattice.PulseIntegral
