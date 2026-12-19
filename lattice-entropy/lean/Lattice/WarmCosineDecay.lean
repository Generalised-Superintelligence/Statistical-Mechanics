module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.PSeries

/-!
# Polynomial decay of periodic smooth Fourier coefficients
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory AddCircle
open scoped ENat ComplexConjugate
namespace Lattice.WarmCosine

abbrev smoothOrder : WithTop ℕ∞ := ↑(⊤ : ℕ∞)

def coefficient (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn (by norm_num : (0:ℝ) < 1) g n

theorem coefficient_bounded {g : ℝ → ℂ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖coefficient g n‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hg.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro n
  rw [coefficient,fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0) ?_).trans
  · norm_num
  · intro x hx
    rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    exact (hC x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)

theorem periodic_derivative {g : ℝ → ℂ} (hp : Function.Periodic g 1) :
    Function.Periodic (deriv g) 1 := by
  intro x
  rw [← deriv_comp_add_const g 1 x]
  have e : (fun x => g (x+1)) = g := funext hp
  rw [e]

theorem derivative_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

theorem coefficient_step {g : ℝ → ℂ} (hg : ContDiff ℝ smoothOrder g)
    (hp : Function.Periodic g 1) {n : ℤ} (hn : n ≠ 0) :
    ‖coefficient g n‖ ≤ ‖coefficient (deriv g) n‖ / |(n:ℝ)| := by
  have hg' := derivative_smooth hg
  have h := fourierCoeffOn_of_hasDerivAt (by norm_num : (0:ℝ) < 1) hn
    (f:=g) (f':=deriv g) (fun x _ => (hg.differentiable (by norm_num) x).hasDerivAt)
    (hg'.continuous.intervalIntegrable 0 1)
  change coefficient g n = _ at h
  have p : g 1 = g 0 := by simpa using hp 0
  rw [p] at h
  simp only [sub_self, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero,
    one_mul] at h
  change coefficient g n = 1 / (-2 * (Real.pi:ℂ) * Complex.I * (n:ℂ)) *
    (-coefficient (deriv g) n) at h
  rw [h,norm_mul,norm_div,norm_one,norm_neg,norm_mul,norm_mul,norm_mul,
    norm_neg]
  have ht : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [ht,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    Complex.norm_I,mul_one,Complex.norm_intCast]
  have nn : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  calc
    _ = ‖coefficient (deriv g) n‖ / (2 * Real.pi * |(n:ℝ)|) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (norm_nonneg _) nn
      nlinarith [Real.two_le_pi, mul_nonneg (show 0 ≤ 2*Real.pi-1 by linarith [Real.two_le_pi]) nn.le]

/-- Every order of inverse polynomial decay follows by integration by
parts, with the periodic endpoint terms vanishing. -/
theorem coefficient_decay {g : ℝ → ℂ} (hg : ContDiff ℝ smoothOrder g)
    (hp : Function.Periodic g 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 → ‖coefficient g n‖ ≤ C / |(n:ℝ)|^k := by
  induction k generalizing g with
  | zero =>
    obtain ⟨C,hC,h⟩ := coefficient_bounded hg.continuous
    exact ⟨C,hC,fun n _ => by simpa using h n⟩
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih (derivative_smooth hg) (periodic_derivative hp)
    refine ⟨C,hC,fun n hn => ?_⟩
    calc
      _ ≤ ‖coefficient (deriv g) n‖ / |(n:ℝ)| := coefficient_step hg hp hn
      _ ≤ (C / |(n:ℝ)|^k) / |(n:ℝ)| :=
        div_le_div_of_nonneg_right (h n hn) (abs_nonneg _)
      _ = _ := by rw [div_div,pow_succ]

end Lattice.WarmCosine
#print axioms Lattice.WarmCosine.coefficient_decay
