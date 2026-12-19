module

public import Lattice.WarmCosineDecay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth Chebyshev expansions from a cosine-periodic Fourier series
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory AddCircle
open scoped ENat ComplexConjugate Classical
namespace Lattice.WarmCosine

local instance periodPositive : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def wave (f : ℝ → ℝ) (t : ℝ) : ℂ := (f (Real.cos (2*Real.pi*t)):ℂ)

theorem wave_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (wave f) :=
  Complex.ofRealCLM.contDiff.comp (hf.comp (Real.contDiff_cos.comp (by fun_prop :
    ContDiff ℝ smoothOrder (fun t : ℝ => 2*Real.pi*t))))

theorem wave_periodic (f : ℝ → ℝ) : Function.Periodic (wave f) 1 := by
  intro t
  simp only [wave,show 2*Real.pi*(t+1) = 2*Real.pi*t+2*Real.pi by ring,Real.cos_add_two_pi]

theorem fourier_exp (n : ℤ) (t : ℝ) :
    fourier (T:=1) n (t : AddCircle (1:ℝ)) =
      Complex.exp ((↑((n:ℝ)*(2*Real.pi*t)):ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem fourier_real (t : ℝ) :
    (fourier (T:=1) 1 (t : AddCircle (1:ℝ))).re = Real.cos (2*Real.pi*t) := by
  rw [fourier_exp,Complex.exp_ofReal_mul_I_re]
  simp

def circle (f : ℝ → ℝ) (hf : Continuous f) : C(AddCircle (1:ℝ),ℂ) :=
  ⟨fun t => (f ((fourier (T:=1) 1 t).re):ℂ),
    Complex.continuous_ofReal.comp (hf.comp
      (Complex.continuous_re.comp (fourier (T:=1) 1).continuous))⟩

theorem circle_coe (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    circle f hf (t : AddCircle (1:ℝ)) = wave f t := by
  change (f ((fourier (T:=1) 1 (t : AddCircle (1:ℝ))).re):ℂ) = _
  rw [fourier_real,wave]

theorem circle_coeff (f : ℝ → ℝ) (hf : Continuous f) (n : ℤ) :
    fourierCoeff (circle f hf) n = coefficient (wave f) n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,coefficient,fourierCoeffOn_eq_integral]
  simp only [zero_add,sub_zero,circle_coe,div_one,one_smul]
  congr 1
  funext x
  congr 1
  have h : (1-0:ℝ) = 1 := sub_zero _
  generalize (1-0:ℝ) = s at *
  subst s
  rfl

def coefficients (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  if n=0 then (coefficient (wave f) 0).re
  else (coefficient (wave f) (n:ℤ)).re+(coefficient (wave f) (-(n:ℤ))).re

private theorem nat_decay_summable (g : ℝ → ℂ) (C : ℝ)
    (hC : ∀ n : ℤ, n ≠ 0 → ‖coefficient g n‖ ≤ C/|(n:ℝ)|^2) :
    Summable (coefficient g) := by
  have s := ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left C
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [← summable_nat_add_iff 1]
    apply ((summable_nat_add_iff 1).mpr s).of_norm_bounded
    intro n
    have e := hC (n+1:ℕ) (by exact_mod_cast Nat.succ_ne_zero n)
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one,abs_of_nonneg
      (show (0:ℝ) ≤ (n:ℝ)+1 by positivity),mul_one_div] using e
  · rw [← summable_nat_add_iff 1]
    apply ((summable_nat_add_iff 1).mpr s).of_norm_bounded
    intro n
    have e := hC (-(n+1:ℤ)) (by exact_mod_cast Nat.succ_ne_zero n)
    simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_neg,
      abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity),mul_one_div,Nat.cast_add,Nat.cast_one] using e

theorem summable_fourier {f : ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Summable (fourierCoeff (circle f hf.continuous)) := by
  obtain ⟨C,_,hC⟩ := coefficient_decay (wave_smooth hf) (wave_periodic f) 2
  exact (nat_decay_summable _ C hC).congr (fun n => (circle_coeff f hf.continuous n).symm)

private theorem weighted_bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℤ, n ≠ 0 → ‖coefficient (wave f) n‖ ≤ C/|(n:ℝ)|^4)
    (n : ℕ) (hn : 0 < n) : |coefficients f n| * ((n:ℝ)+1)^2 ≤ 8*C / (n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := h (n:ℤ) (by exact_mod_cast hn.ne')
  have h₂ := h (-(n:ℤ)) (by simpa using (show (n:ℤ) ≠ 0 by exact_mod_cast hn.ne'))
  simp only [Int.cast_natCast,Int.cast_neg,abs_neg,abs_of_pos hn'] at h₁ h₂
  have p : |coefficients f n| ≤ 2*C/(n:ℝ)^4 := by
    rw [coefficients,ite_eq_right hn.ne']
    calc
      _ ≤ |(coefficient (wave f) ↑n).re| + |(coefficient (wave f) (-↑n)).re| := abs_add_le _ _
      _ ≤ ‖coefficient (wave f) ↑n‖+‖coefficient (wave f) (-↑n)‖ :=
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)
  have q : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) hn'.le]
  calc
    _ ≤ (2*C/(n:ℝ)^4)*(4*(n:ℝ)^2) :=
      mul_le_mul p q (sq_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem summable_coefficients {f : ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Summable (fun n : ℕ => |coefficients f n| * ((n:ℝ)+1)^2) := by
  obtain ⟨C,hC,h⟩ := coefficient_decay (wave_smooth hf) (wave_periodic f) 4
  have s := ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left (8*C)
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr s).of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  simpa only [mul_one_div] using weighted_bound hC h (n+1) (Nat.succ_pos n)

theorem fourier_pair (n : ℤ) (t : ℝ) :
    (fourier (T:=1) n (t : AddCircle (1:ℝ)) + fourier (T:=1) n ((-t:ℝ) : AddCircle (1:ℝ)))/2 =
      (Real.cos ((n:ℝ)*(2*Real.pi*t)):ℂ) := by
  rw [fourier_exp,fourier_exp,show (n:ℝ)*(2*Real.pi*(-t)) = -((n:ℝ)*(2*Real.pi*t)) by ring,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem cosine_sum_int {f : ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) (t : ℝ) :
    HasSum (fun n : ℤ => (coefficient (wave f) n).re * Real.cos ((n:ℝ)*(2*Real.pi*t)))
      (f (Real.cos (2*Real.pi*t))) := by
  have h₁ := has_pointwise_sum_fourier_series_of_summable (summable_fourier hf) (t : AddCircle (1:ℝ))
  have h₂ := has_pointwise_sum_fourier_series_of_summable (summable_fourier hf) ((-t:ℝ) : AddCircle (1:ℝ))
  have h := (h₁.add h₂).div_const (2:ℂ)
  simp only [circle_coe,wave,show 2*Real.pi*(-t) = -(2*Real.pi*t) by ring,Real.cos_neg,
    ← Complex.ofReal_add] at h
  have hs : HasSum (fun n : ℤ => coefficient (wave f) n *
      (Real.cos ((n:ℝ)*(2*Real.pi*t)):ℂ)) (f (Real.cos (2*Real.pi*t)):ℂ) := by
    have e : ((↑(f (Real.cos (2*Real.pi*t))+f (Real.cos (2*Real.pi*t))):ℂ)/2) =
      (f (Real.cos (2*Real.pi*t)):ℂ) := by push_cast; ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    rw [smul_eq_mul,smul_eq_mul,circle_coeff,← mul_add,mul_div_assoc,fourier_pair]
  have r := RCLike.hasSum_re ℂ hs
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using r

theorem cosine_sum {f : ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) (t : ℝ) :
    HasSum (fun n : ℕ => coefficients f n * Real.cos ((n:ℝ)*(2*Real.pi*t)))
      (f (Real.cos (2*Real.pi*t))) := by
  have h := (cosine_sum_int hf t).nat_add_neg
  simp only [Int.cast_natCast,Int.cast_neg,neg_mul,Real.cos_neg,Int.cast_zero,
    zero_mul,Real.cos_zero,mul_one,← add_mul] at h
  have e := h.sub (hasSum_ite_eq (0:ℕ) (coefficient (wave f) 0).re)
  rw [add_sub_cancel_right] at e
  refine e.congr_fun fun n => ?_
  by_cases hn : n=0
  · subst n
    simp [coefficients]
  · simp [coefficients,hn]

theorem chebyshev_sum {f : ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f)
    {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => coefficients f n * (Polynomial.Chebyshev.T ℝ (n:ℤ)).eval x)
      (f x) := by
  have t := cosine_sum hf (Real.arccos x / (2*Real.pi))
  have e : 2*Real.pi*(Real.arccos x/(2*Real.pi)) = Real.arccos x := by
    field_simp [Real.pi_ne_zero]
  rw [e,Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2] at t
  refine t.congr_fun fun n => ?_
  have z := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (n:ℤ)
  rw [Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2] at z
  rw [z]
  simp

/-- Global smooth functions have Chebyshev coefficients with summable
quadratic weights. -/
theorem smooth_expansion (f : ℝ → ℝ) (hf : ContDiff ℝ smoothOrder f) :
    ∃ c : ℕ → ℝ, Summable (fun n => |c n| * ((n:ℝ)+1)^2) ∧
      ∀ x : ℝ, |x| ≤ 1 → HasSum
        (fun n => c n * (Polynomial.Chebyshev.T ℝ (n:ℤ)).eval x) (f x) :=
  ⟨coefficients f,summable_coefficients hf,fun _ h => chebyshev_sum hf h⟩

end Lattice.WarmCosine
#print axioms Lattice.WarmCosine.smooth_expansion
