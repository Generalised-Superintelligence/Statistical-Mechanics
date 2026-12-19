module

public import Dipolar.CrossingCost

/-!
# Translated sums of integer filters

The first binomial factor makes each output even. An arbitrary finite
sum of its translates retains parity, including sums with an odd number
of terms. This gives a linear magnetization estimate with the full
multiplicity of the sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.LinearFilter
open Dipolar.IntegerFilter (weight output)

namespace Dipolar.EvenSignal

def multiplier : List Site → Symbol
  | [] => fun _ => 1
  | a :: l => fun k => multiplier l k * (1 + wave a k)
def signal (l : List Site) (d : ℕ → Site) (h : ℕ) (x : Config) :=
  ∑ i ∈ range h, output l (shift (d i) x)
def amplitude (d : ℕ → Site) (h : ℕ) (k : Space) :=
  ∑ i ∈ range h, wave (d i) k

theorem response (l : List Site) : Response (output l) (multiplier l) := by
  induction l with
  | nil => exact Neighbours.origin
  | cons a l ih =>
    simp only [multiplier,mul_add,mul_one]
    exact ih.add (ih.move a)

theorem squared (l : List Site) (k : Space) :
    Complex.normSq (multiplier l k) = 2^l.length * weight l k := by
  induction l with
  | nil => simp [multiplier,weight]
  | cons a l ih =>
    have e : Complex.normSq (wave a k) = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self,Neighbours.norm_one,Complex.ofReal_one]
    rw [multiplier,Complex.normSq_mul,ih,Complex.normSq_add,e,weight,List.length_cons,pow_succ]
    simp only [Complex.normSq_one,one_mul,Complex.conj_re,mode]
    ring

theorem sum_response (l : List Site) (d : ℕ → Site) (h : ℕ) :
    Response (signal l d h) (fun k => multiplier l k * amplitude d h k) := by
  induction h with
  | zero =>
    unfold signal
    simpa only [amplitude,range_zero,sum_empty,mul_zero,zero_mul,Complex.ofReal_zero]
      using (Neighbours.origin.scale 0)
  | succ h ih =>
    unfold signal amplitude at *
    simp only [sum_range_succ,mul_add]
    exact ih.add ((response l).move _)

theorem even (l : List Site) (ne : l ≠ []) (d : ℕ → Site) (h : ℕ) (x : Config) :
    ∃ z : ℤ, signal l d h x = 2*z := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil ne
  induction h with
  | zero => exact ⟨0,by simp [signal]⟩
  | succ h ih =>
    obtain ⟨u,p⟩ := ih
    obtain ⟨v,q⟩ := IntegerFilter.parity l (shift (d h) x) (shift a (shift (d h) x))
    refine ⟨u+v,?_⟩
    rw [signal,sum_range_succ,← signal,p,Int.cast_add,mul_add]
    simp only [output,q]

theorem point (l : List Site) (ne : l ≠ []) (d : ℕ → Site) (h : ℕ) (x : Config) :
    2 * |signal l d h x| ≤ signal l d h x * signal l d h x := by
  obtain ⟨z,e⟩ := even l ne d h x
  have a : |z| ≤ z*z := by
    rcases le_or_gt 0 z with p|p
    · rw [abs_of_nonneg p];nlinarith
    · rw [abs_of_neg p];nlinarith
  have v : |(z:ℝ)| ≤ (z:ℝ)*z := by exact_mod_cast a
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem expectation (inv : Invariant μ) (l : List Site) (d : ℕ → Site) (h : ℕ) :
    (∫ x, signal l d h x ∂μ) = h * (2^l.length * magnetization μ) := by
  unfold signal
  have e (i : ℕ) : (∫ x, output l (shift (d i) x) ∂μ) = 2^l.length * magnetization μ :=
    ((inv (d i)).integral_comp' (output l)).trans (IntegerFilter.expectation inv l)
  have a (i : ℕ) : Integrable (fun x => output l (shift (d i) x)) μ :=
    Corners.integrable ((IntegerFilter.continuous_output l).comp (Corners.continuous_shift (d i)))
  rw [integral_finsetSum _ (fun i _ => a i)]
  simp only [e,sum_const,card_range,nsmul_eq_mul]

theorem lower (inv : Invariant μ) (p : Represents (pair μ) ν)
    (l : List Site) (ne : l ≠ []) (d : ℕ → Site) (h : ℕ) :
    2 * h * |magnetization μ| ≤
      ∫ k, weight l k * ‖amplitude d h k‖^2 ∂(ν : Measure Space) := by
  have r := sum_response l d h
  have e := covariance inv p r r
  simp only [dot,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_mul,squared,
    Complex.normSq_eq_norm_sq (amplitude d h _),mul_assoc,integral_const_mul] at e
  have a := integral_mono ((Corners.integrable (μ := μ) r.continuous.1).abs.const_mul 2)
    (Corners.integrable (r.continuous.1.mul r.continuous.1)) (point l ne d h)
  simp only [integral_const_mul,Pi.mul_apply,e] at a
  have t := norm_integral_le_integral_norm (μ := μ) (signal l d h)
  simp only [Real.norm_eq_abs,expectation inv,abs_mul,abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h),
    abs_of_pos (by positivity : (0:ℝ)<2^l.length)] at t
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^l.length)
  linarith only [a,t]

end Dipolar.EvenSignal
