module

public import Lattice.PoissonTest
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Poisson atoms in the imaginary part of the scalar tilted response
-/

@[expose] public section
noncomputable section
open Set
namespace Lattice.SiteTilt

def pole (y u : ℝ) : ℂ := (u:ℂ) + (y:ℂ)*Complex.I
def field (y u : ℝ) : ℂ := Complex.log (1-(pole y u)⁻¹)
def scalar (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp z * x / (1+(Complex.exp z-1)*x)

private theorem pole_re (y u : ℝ) : (pole y u).re = u := by
  simp [pole,Complex.mul_re]

private theorem pole_im (y u : ℝ) : (pole y u).im = y := by
  simp [pole,Complex.mul_im]

private theorem pole_ne_zero {y : ℝ} (p : 0 < y) (u : ℝ) : pole y u ≠ 0 := by
  intro h
  have e := congrArg Complex.im h
  rw [pole_im,Complex.zero_im] at e
  linarith

theorem exponential_im {y : ℝ} (p : 0 < y) (u : ℝ) :
    0 < (1-(pole y u)⁻¹).im := by
  rw [Complex.sub_im,Complex.one_im,Complex.inv_im,pole_im,zero_sub,neg_div,neg_neg]
  exact div_pos p (Complex.normSq_pos.mpr (pole_ne_zero p u))

theorem exponential {y : ℝ} (p : 0 < y) (u : ℝ) :
    Complex.exp (field y u) = 1-(pole y u)⁻¹ := by
  unfold field
  apply Complex.exp_log
  intro h
  have e := exponential_im p u
  rw [h,Complex.zero_im] at e
  exact lt_irrefl _ e

theorem angle {y : ℝ} (p : 0 < y) (u : ℝ) :
    (field y u).im ∈ Ioo (0:ℝ) Real.pi := by
  have e := exponential_im p u
  rw [field,Complex.log_im]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr e.le) ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr e.ne')⟩
  intro h
  exact e.ne' ((Complex.arg_eq_zero_iff.mp h.symm).2)

theorem scalar_atom {y : ℝ} (p : 0 < y) (u x : ℝ) :
    PoissonTest.atom y u x = (scalar (field y u) x).im := by
  let w := pole y u
  have n : w ≠ 0 := pole_ne_zero p u
  have m : w-(x:ℂ) ≠ 0 := by
    intro h
    have e := congrArg Complex.im h
    rw [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,sub_zero] at e
    change (pole y u).im = 0 at e
    rw [pole_im] at e
    linarith
  rw [scalar,exponential p u]
  change PoissonTest.atom y u x = ((1-w⁻¹)*(x:ℂ)/(1+((1-w⁻¹)-1)*(x:ℂ))).im
  have d : 1+((1-w⁻¹)-1)*(x:ℂ) = (w-(x:ℂ))/w := by
    field_simp
    ring
  rw [d,div_div_eq_mul_div]
  have f : (1-w⁻¹)*(x:ℂ)*w/(w-(x:ℂ)) =
      (x:ℂ) + (↑(x*(x-1)):ℂ)/(w-(x:ℂ)) := by
    push_cast
    field_simp
    ring
  rw [f,Complex.add_im,Complex.ofReal_im,zero_add,div_eq_mul_inv,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.inv_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
  change x*(1-x)*PoissonTest.kernel y u x =
    x*(x-1)*(-(pole y u).im/Complex.normSq (pole y u-(x:ℂ)))
  rw [pole_im,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
    Complex.sub_im,Complex.ofReal_im,sub_zero,pole_re,pole_im]
  unfold PoissonTest.kernel
  rw [show (u-x)*(u-x)+y*y = (x-u)^2+y^2 by ring]
  ring

/-- The scalar affine denominator has no zero in the open strip. -/
theorem denominator {z : ℂ} (p : |z.im| < Real.pi) {x : ℝ}
    (h : x ∈ Icc (0:ℝ) 1) : 1+(Complex.exp z-1)*(x:ℂ) ≠ 0 := by
  let c := Complex.exp ((↑(-(z.im/2)):ℂ)*Complex.I)
  have v : 0 < c.re := by
    unfold c
    rw [Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,add_zero]
    obtain ⟨a,b⟩ := abs_lt.mp p
    constructor <;> linarith
  have w : 0 < (c*Complex.exp z).re := by
    unfold c
    rw [← Complex.exp_add,Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero]
    obtain ⟨a,b⟩ := abs_lt.mp p
    constructor <;> linarith
  have e : c*(1+(Complex.exp z-1)*(x:ℂ)) =
      (↑(1-x):ℂ)*c + (x:ℂ)*(c*Complex.exp z) := by push_cast; ring
  have k : 0 < (c*(1+(Complex.exp z-1)*(x:ℂ))).re := by
    rw [e,Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_mul,sub_zero,sub_zero]
    rcases h.1.eq_or_lt with n|n
    · rw [← n]
      simpa using v
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) v.le) (mul_pos n w)
  intro b
  rw [b,mul_zero,Complex.zero_re] at k
  exact lt_irrefl _ k

end Lattice.SiteTilt
