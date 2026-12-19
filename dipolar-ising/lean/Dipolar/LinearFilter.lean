module

public import Dipolar.Corners

/-!
# Real spin filters and their complex Fourier multipliers

The covariance identity is proved for finite linear combinations of
translates. The inductive description is closed under shifting the
whole filter, so nested differences need no coefficient expansion.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw

namespace Dipolar.LinearFilter

abbrev Signal := Config → ℝ
abbrev Symbol := Space → ℂ

inductive Response : Signal → Symbol → Prop
  | site (a : Site) : Response (spin a) (wave a)
  | add {f g : Signal} {s t : Symbol} (l : Response f s) (r : Response g t) :
      Response (fun x => f x + g x) (fun k => s k + t k)
  | scale {f : Signal} {s : Symbol} (a : ℝ) (l : Response f s) :
      Response (fun x => a*f x) (fun k => a*s k)

variable {f g : Signal} {s t : Symbol} {μ : Measure Config} {ν : ProbabilityMeasure Space}

theorem Response.continuous (l : Response f s) : Continuous f ∧ Continuous s := by
  induction l with
  | site a => exact ⟨Corners.continuous_spin _,(wave a).continuous⟩
  | add _ _ i j => exact ⟨i.1.add j.1,i.2.add j.2⟩
  | scale _ _ i => exact ⟨continuous_const.mul i.1,continuous_const.mul i.2⟩

theorem Response.sub (l : Response f s) (r : Response g t) :
    Response (fun x => f x - g x) (fun k => s k - t k) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,sub_eq_add_neg]
    using l.add (r.scale (-1))

theorem Response.move (l : Response f s) (a : Site) :
    Response (fun x => f (shift a x)) (fun k => s k * wave a k) := by
  induction l with
  | site b =>
    simp only [spin_shift,← wave_add]
    exact .site _
  | add _ _ i j =>
    simp only [add_mul]
    exact i.add j
  | scale z _ i =>
    simp only [mul_assoc]
    exact i.scale z

def dot (s t : Symbol) (k : Space) : ℝ := (conj (s k)*t k).re
def Cov (μ : Measure Config) (ν : ProbabilityMeasure Space) (f : Signal) (s : Symbol)
    (g : Signal) (t : Symbol) :=
  (∫ x, f x * g x ∂μ) = ∫ k, dot s t k ∂(ν : Measure Space)

theorem dot_symm (s t : Symbol) (k : Space) : dot s t k = dot t s k := by
  simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem Cov.symm (l : Cov μ ν f s g t) : Cov μ ν g t f s := by
  unfold Cov
  simp_rw [mul_comm (g _) (f _),dot_symm t s]
  exact l

theorem Cov.scale (l : Cov μ ν f s g t) (a : ℝ) :
    Cov μ ν f s (fun x => a*g x) (fun k => a*t k) := by
  have h (k) : dot s (fun k => a*t k) k = a * dot s t k := by
    rw [dot,dot,mul_left_comm,Complex.re_ofReal_mul]
  unfold Cov
  simp_rw [h,mul_left_comm (f _) a]
  rw [integral_const_mul,integral_const_mul,l]

variable [IsProbabilityMeasure μ]

theorem integrable {v : Space → ℝ} (h : Continuous v) : Integrable v (ν : Measure Space) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem dot_int (l : Response f s) (r : Response g t) :
    Integrable (dot s t) (ν : Measure Space) := by
  have a := l.continuous.2
  have b := r.continuous.2
  exact integrable (Complex.continuous_re.comp ((a.star).mul b))

theorem Cov.add {h : Signal} {u : Symbol} (a : Cov μ ν f s g t) (b : Cov μ ν f s h u)
    (l : Response f s) (r : Response g t) (w : Response h u) :
    Cov μ ν f s (fun x => g x + h x) (fun k => t k + u k) := by
  have e (k) : dot s (fun k => t k + u k) k = dot s t k + dot s u k := by
    simp only [dot,mul_add,Complex.add_re]
  unfold Cov
  simp_rw [e,mul_add]
  have x : Continuous (fun x => f x * g x) := l.continuous.1.mul r.continuous.1
  have y : Continuous (fun x => f x * h x) := l.continuous.1.mul w.continuous.1
  rw [Corners.add x y,integral_add (dot_int l r) (dot_int l w),a,b]

theorem single (inv : Invariant μ) (p : Represents (pair μ) ν) (a : Site)
    (r : Response g t) : Cov μ ν (spin a) (wave a) g t := by
  induction r with
  | site b =>
    have e (k : Space) : dot (wave a) (wave b) k = mode (b-a) k := by
      rw [dot,mode,sub_eq_add_neg,wave_add,wave_neg,mul_comm]
    unfold Cov
    simp_rw [e]
    rw [p,centered inv]
  | add r w i j => exact i.add j (.site _) r w
  | scale z _ i => exact i.scale z

theorem covariance (inv : Invariant μ) (p : Represents (pair μ) ν)
    (l : Response f s) (r : Response g t) :
    (∫ x, f x * g x ∂μ) = ∫ k, dot s t k ∂(ν : Measure Space) := by
  change Cov μ ν f s g t
  induction r with
  | site b => exact (single inv p b l).symm
  | add r w i j => exact i.add j l r w
  | scale z _ i => exact i.scale z

end Dipolar.LinearFilter
