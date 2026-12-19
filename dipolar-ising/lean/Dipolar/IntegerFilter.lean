module

public import Dipolar.Corners

/-!
# A magnetization bound for every product of binomial filters

Each factor replaces a spin field F by its sum with a translate.
After the first step the output is an even integer at each site.
Consequently its second moment is at least twice the absolute first
moment. The Fourier multiplier of a normalized step is 1 + cos(a·t).
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw

namespace Dipolar.IntegerFilter

def output : List Site → Config → ℝ
  | [] => spin 0
  | a :: l => fun x => output l x + output l (shift a x)

def weight : List Site → Space → ℝ
  | [] => fun _ => 1
  | a :: l => fun t => (1 + mode a t) * weight l t

@[fun_prop] theorem continuous_mode (a : Site) : Continuous (mode a) := Torus.continuous a

@[fun_prop] theorem continuous_output (l : List Site) : Continuous (output l) := by
  induction l with
  | nil => exact Corners.continuous_spin 0
  | cons a l ih => exact ih.add (ih.comp (Corners.continuous_shift a))

@[fun_prop] theorem continuous_weight (l : List Site) : Continuous (weight l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (continuous_const.add (continuous_mode _)).mul ih

theorem weight_nonneg (l : List Site) (t : Space) : 0 ≤ weight l t := by
  induction l with
  | nil => exact zero_le_one
  | cons a l ih =>
    have h := bounded a t
    rw [Real.norm_eq_abs,abs_le] at h
    exact mul_nonneg (by linarith only [h.1]) ih

theorem parity (l : List Site) (x y : Config) :
    ∃ z : ℤ, output l x + output l y = 2 * z := by
  induction l generalizing x y with
  | nil =>
    unfold output spin
    cases x 0 <;> cases y 0
    · exact ⟨-1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
  | cons a l ih =>
    obtain ⟨z,h⟩ := ih x (shift a x)
    obtain ⟨w,k⟩ := ih y (shift a y)
    exact ⟨z+w,by simp only [output,h,k,Int.cast_add,mul_add]⟩

theorem local_bound (l : List Site) (ne : l ≠ []) (x : Config) :
    2 * |output l x| ≤ output l x * output l x := by
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨z,e⟩ := parity r x (shift a x)
  have h : |z| ≤ z * z := by
    rcases le_or_gt 0 z with p|p
    · rw [abs_of_nonneg p]; nlinarith
    · rw [abs_of_neg p]; nlinarith
  have u : |(z:ℝ)| ≤ (z:ℝ) * z := by exact_mod_cast h
  simp only [output,e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [u]

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem expectation (inv : Invariant μ) (l : List Site) :
    (∫ x, output l x ∂μ) = 2 ^ l.length * magnetization μ := by
  induction l with
  | nil => simp [output,magnetization]
  | cons a l ih =>
    rw [output,Corners.add,(inv a).integral_comp' (output l),ih,List.length_cons,pow_succ] <;>
      first | fun_prop | ring

def cov (l : List Site) (a : Site) (x : Config) := output l x * output l (shift a x)
def moment (ν : ProbabilityMeasure Space) (l : List Site) (a : Site) :=
  ∫ t, weight l t * mode a t ∂(ν : Measure Space)

@[fun_prop] theorem continuous_cov (l : List Site) (a : Site) : Continuous (cov l a) := by
  unfold cov; fun_prop

theorem cov_step (inv : Invariant μ) (l : List Site) (b a : Site) :
    (∫ x, cov (b::l) a x ∂μ) = 2 * (∫ x, cov l a x ∂μ) +
      (∫ x, cov l (a+b) x ∂μ) + (∫ x, cov l (a-b) x ∂μ) := by
  have e (x : Config) : cov (b::l) a x = cov l a x + cov l a (shift b x) +
      cov l (a+b) x + cov l (a-b) (shift b x) := by
    simp only [cov,output,shift_add,sub_add_cancel,add_comm b a]
    ring
  simp_rw [e]
  rw [Corners.add,Corners.add,Corners.add,(inv b).integral_comp' (cov l a),
    (inv b).integral_comp' (cov l (a-b)),two_mul] <;> fun_prop

theorem moment_step (ν : ProbabilityMeasure Space) (l : List Site) (b a : Site) :
    2 * moment ν (b::l) a = 2 * moment ν l a + moment ν l (a+b) + moment ν l (a-b) := by
  have e (t : Space) : 2 * (weight (b::l) t * mode a t) =
      2 * (weight l t * mode a t) + weight l t * mode (a+b) t + weight l t * mode (a-b) t := by
    rw [weight]
    linear_combination 2 * weight l t * Torus.product a b t
  have add {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) :
      (∫ t, f t + g t ∂(ν : Measure Space)) =
        (∫ t, f t ∂(ν : Measure Space)) + ∫ t, g t ∂(ν : Measure Space) :=
    integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  unfold moment
  rw [← integral_const_mul]
  simp_rw [e]
  rw [add,add,integral_const_mul] <;> fun_prop

theorem covariance (inv : Invariant μ) (p : Represents (pair μ) ν) (l : List Site) (a : Site) :
    (∫ x, cov l a x ∂μ) = 2 ^ l.length * moment ν l a := by
  induction l generalizing a with
  | nil =>
    simp only [cov,output,spin_shift,zero_add,moment,weight,one_mul,List.length_nil,pow_zero]
    exact (p a).symm
  | cons b l ih =>
    rw [cov_step inv,ih,ih,ih,List.length_cons,pow_succ]
    linear_combination -(2 ^ l.length : ℝ) * moment_step ν l b a

theorem lower (inv : Invariant μ) (p : Represents (pair μ) ν) (l : List Site) (ne : l ≠ []) :
    2 * |magnetization μ| ≤ ∫ t, weight l t ∂(ν : Measure Space) := by
  have h := covariance inv p l 0
  simp only [cov,shift_zero,moment,mode_zero,mul_one] at h
  have u := integral_mono ((Corners.integrable (μ := μ) (continuous_output l)).abs.const_mul 2)
    (Corners.integrable ((continuous_output l).mul (continuous_output l))) (local_bound l ne)
  simp only [integral_const_mul,Pi.mul_apply,h] at u
  have w := norm_integral_le_integral_norm (μ := μ) (output l)
  simp only [Real.norm_eq_abs,expectation inv,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^l.length)] at w
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^l.length)
  linarith only [u,w]

end Dipolar.IntegerFilter
