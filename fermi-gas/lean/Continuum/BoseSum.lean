module

public import Continuum.RankShift
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Two positive series and their exact half-line integrals
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Real (exp log)
namespace Continuum.BoseSum

def heat (a x : ℝ) := exp (-(a*x))
def potential (a x : ℝ) := -log (1-heat a x)
def energy (a x : ℝ) := a*x*heat a x/(1-heat a x)

def term (a : ℝ) (n : ℕ) (x : ℝ) := heat a x^(n+1)/(n+1:ℝ)
def mode (a : ℝ) (n : ℕ) (x : ℝ) := a*x*heat a x^(n+1)

variable {a x : ℝ}

theorem positive (p : 0 < a) (k : 0 < x) : heat a x ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos p k))⟩

theorem potential_series (p : 0 < a) (k : 0 < x) :
    HasSum (fun n => term a n x) (potential a x) :=
  Real.hasSum_pow_div_log_of_abs_lt_one (by
    rw [abs_of_pos (positive p k).1]; exact (positive p k).2)

theorem energy_series (p : 0 < a) (k : 0 < x) :
    HasSum (fun n => mode a n x) (energy a x) := by
  have e := positive p k
  rw [energy,div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one e.1.le e.2).mul_left _).congr_fun ?_
  intro n
  rw [mode,pow_succ]
  ring

theorem power (a x : ℝ) (n : ℕ) :
    heat a x ^ (n+1) = exp (-((n+1:ℝ)*a)*x) := by
  rw [heat,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem integral_term (p : 0 < a) (n : ℕ) :
    (∫ x in Ioi 0, term a n x) = (1/a)*(1/(n+1:ℝ)^2) := by
  simp_rw [term,power]
  rw [integral_div,integral_exp_mul_Ioi (by
    exact neg_neg_of_pos (by positivity) : -((n+1:ℝ)*a)<0),mul_zero,Real.exp_zero]
  field_simp

theorem gamma (p : 0 < a) :
    (∫ x in Ioi (0:ℝ), x*exp (-(a*x))) = (1/a)^2 := by
  have j := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) p
  have u : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,one_mul]
  rw [u,mul_one,Real.rpow_two] at j
  simpa only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one] using j

theorem integral_mode (p : 0 < a) (n : ℕ) :
    (∫ x in Ioi 0, mode a n x) = (1/a)*(1/(n+1:ℝ)^2) := by
  simp_rw [mode,power,mul_assoc a,neg_mul]
  rw [integral_const_mul,gamma (by positivity : 0 < (n+1:ℝ)*a)]
  field_simp

def mass (a : ℝ) := (1/a)*(Real.pi^2/6)

theorem sum (p : 0 < a) {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → HasSum (fun n => F n x) (f x))
    (k : ∀ n x, 0 < x → 0 ≤ F n x)
    (j : ∀ n : ℕ, (∫ x in Ioi 0, F n x) = (1/a)*(1/(n+1:ℝ)^2)) :
    IntegrableOn f (Ioi (0:ℝ)) ∧ (∫ x in Ioi 0, f x) = mass a := by
  have b : HasSum (fun n : ℕ => ∫ x in Ioi 0, F n x) (mass a) := by
    simp_rw [j]
    have r := (hasSum_nat_add_iff (f := fun n : ℕ => (1:ℝ)/n^2)
      (g := Real.pi^2/6) 1).mpr (by simpa using hasSum_zeta_two)
    simp only [Nat.cast_add,Nat.cast_one] at r
    exact r.mul_left _
  have v (n : ℕ) : IntegrableOn (F n) (Ioi (0:ℝ)) := by
    by_contra c
    exact (show (1/a)*(1/(n+1:ℝ)^2) ≠ 0 by positivity)
      ((j n).symm.trans (integral_undef c))
  have y : Summable (fun n => ∫ x in Ioi (0:ℝ), ‖F n x‖) := by
    refine b.summable.congr (fun n => integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (Real.norm_of_nonneg (k _ _ hx)).symm
  have w : (∫ x in Ioi (0:ℝ), f x) = mass a := by
    refine (Eq.trans ?_ (integral_tsum_of_summable_integral_norm v y).symm).trans b.tsum_eq
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (h x hx).tsum_eq.symm
  refine ⟨?_,w⟩
  by_contra n
  exact (show mass a ≠ 0 by unfold mass; positivity) (w.symm.trans (integral_undef n))

theorem first (p : 0 < a) :
    IntegrableOn (potential a) (Ioi 0) ∧ (∫ x in Ioi 0, potential a x) = mass a :=
  sum p (fun _ h => potential_series p h)
    (fun _ _ _ => by unfold term heat; positivity) (integral_term p)

theorem second (p : 0 < a) :
    IntegrableOn (energy a) (Ioi 0) ∧ (∫ x in Ioi 0, energy a x) = mass a :=
  sum p (fun _ h => energy_series p h)
    (fun _ _ _ => by unfold mode heat; positivity) (integral_mode p)

end Continuum.BoseSum
