module

public import Dipolar.WallSeries

/-!
# Summing the bonds seen from a wall

Antiperiodicity expresses the generating function as a single
boundary term plus a multiple of itself.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.StrongPlaquette Dipolar.RectangleSplit

open Dipolar.PlaneEnergy Dipolar.PatternTable
open Dipolar.SpectralGap (sign sign_zero sign_one sign_norm sign_neg)
open Dipolar.WallProfile
namespace Dipolar.RunSeries

def total (w : ℕ) (i : ℤ) := ∑' k : ℕ, kernel false (k+1) * bond w i (k+1)
def term (w : ℕ) (i : ℤ) (k : ℕ) (p : Space) := amplitude false p * ratio false p ^ k * bond w i (k+1)
def value (w : ℕ) (p : Space) := amplitude false p * ratio false p ^ (w-1) / (1+ratio false p ^ w)
def line (w : ℕ) := 4 * ∫ p, value w p ∂law false
def field (w : ℕ) (i : ℤ) (J : ℝ) := 4 * (J * bond w i 1 - total w i)

variable {w : ℕ} {i : ℤ}

theorem absolute (w : ℕ) (i : ℤ) : Summable (fun k : ℕ => kernel false (k+1) * bond w i (k+1)) := by
  apply Summable.of_norm_bounded (kernel_sum false)
  intro k
  rw [norm_mul,Real.norm_of_nonneg (kernel_pos false k).le]
  exact mul_le_of_le_one_right (kernel_pos false k).le (bound _ _ _)

theorem summand (w : ℕ) (i : ℤ) (k : ℕ) : Integrable (term w i k) (law false) :=
  (PhysicalMix.term_integrable false k).mul_const _

theorem integral (w : ℕ) (i : ℤ) (k : ℕ) :
    (∫ p, term w i k p ∂law false) = kernel false (k+1) * bond w i (k+1) := by
  rw [representation,← integral_mul_const]
  rfl

theorem domination (w : ℕ) (i : ℤ) : Summable (fun k => ∫ p, ‖term w i k p‖ ∂law false) := by
  refine (kernel_sum false).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
  rw [representation]
  apply integral_mono_ae (summand w i k).norm (PhysicalMix.term_integrable false k)
  filter_upwards [valid false] with p v
  rw [term,norm_mul,Real.norm_of_nonneg (mul_pos v.1 (pow_pos v.2.1 k)).le]
  exact mul_le_of_le_one_right (mul_pos v.1 (pow_pos v.2.1 k)).le (bound _ _ _)

theorem ae (p : 0 < w) (e : wall w i) : (fun t => ∑' k, term w i k t) =ᵐ[law false] -value w := by
  filter_upwards [valid false] with t v
  have h := (WallSeries.series p e v.2.1 v.2.2).mul_left (amplitude false t)
  simp only [← mul_assoc,mul_neg,← mul_div_assoc] at h
  exact h.tsum_eq

theorem finite (p : 0 < w) : Integrable (value w) (law false) := by
  have h : wall w 0 := Or.inl (Int.zero_emod _)
  simpa only [neg_neg] using ((PlaneKernel.sum_integrable (summand w 0)
    (domination w 0)).congr (ae p h)).neg

theorem evaluate (p : 0 < w) (e : wall w i) :
    total w i = -(∫ t, value w t ∂law false) := by
  unfold total
  simp_rw [← integral]
  rw [integral_tsum_of_summable_integral_norm (summand w i) (domination w i),← integral_neg]
  exact integral_congr_ae (ae p e)

theorem endpoint (p : 2 ≤ w) (e : wall w i) (J : ℝ) : field w i J = line w := by
  have a : 0 < w := by omega
  rw [field,at_wall a e (by decide : (0:ℤ)<1) (by omega),evaluate a e,mul_zero,zero_sub,neg_neg]
  rfl

theorem strict {g : Space → ℝ} (s : Integrable g (law false))
    (h : ∀ᵐ t ∂law false, 0 < g t) : 0 < ∫ t, g t ∂law false := by
  have nn : 0 ≤ᵐ[law false] g := h.mono (fun _ p => p.le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun e => ?_
  obtain ⟨t,v,z⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae nn s).mp e.symm)).exists
  exact v.ne' z

theorem positive {w : ℕ} (p : 0 < w) : 0 < line w := by
  apply mul_pos (by norm_num) (strict (finite p) _)
  filter_upwards [valid false] with t v
  obtain ⟨a,b,c⟩ := v
  unfold value
  positivity

theorem decrease {w : ℕ} (p : 0 < w) : line (w+1) < line w := by
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ) < 4)
  apply sub_pos.mp
  rw [← integral_sub (finite p) (finite (Nat.succ_pos _))]
  apply strict ((finite p).sub (finite (Nat.succ_pos _)))
  filter_upwards [valid false] with t v
  obtain ⟨a,b,c⟩ := v
  apply sub_pos.mpr
  unfold value
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,div_lt_div_iff₀ (by positivity) (by positivity)]
  have d := mul_pos (mul_pos a (pow_pos b (w-1))) (sub_pos.mpr c)
  have e : ratio false t ^ w = ratio false t ^ (w-1) * ratio false t := by
    rw [← pow_succ,Nat.sub_add_cancel p]
  rw [pow_succ,e]
  linarith only [d]

end Dipolar.RunSeries
