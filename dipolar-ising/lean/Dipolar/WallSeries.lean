module

public import Dipolar.WallProfile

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
namespace Dipolar.WallSeries

def total (w : ℕ) (i : ℤ) := ∑' k : ℕ, kernel true (k+1) * bond w i (k+1)
def term (w : ℕ) (i : ℤ) (k : ℕ) (p : Space) := amplitude true p * ratio true p ^ k * bond w i (k+1)
def value (w : ℕ) (p : Space) := amplitude true p * ratio true p ^ (w-1) / (1+ratio true p ^ w)
def line (w : ℕ) := 4 * ∫ p, value w p ∂law true
def field (w : ℕ) (i : ℤ) (J : ℝ) := 4 * (J * bond w i 1 - total w i)

variable {w : ℕ} {i : ℤ}

theorem absolute (w : ℕ) (i : ℤ) : Summable (fun k : ℕ => kernel true (k+1) * bond w i (k+1)) := by
  apply Summable.of_norm_bounded (kernel_sum true)
  intro k
  rw [norm_mul,Real.norm_of_nonneg (kernel_pos true k).le]
  exact mul_le_of_le_one_right (kernel_pos true k).le (bound _ _ _)

theorem series (p : 0 < w) (e : wall w i) {r : ℝ} (a : 0 < r) (b : r < 1) :
    HasSum (fun k : ℕ => r^k * bond w i (k+1)) (-(r^(w-1)/(1+r^w))) := by
  let f := fun k : ℕ => r^k * bond w i (k+1)
  have s : Summable f := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one a.le b)
    intro k
    rw [show f k = _ from rfl,norm_mul,Real.norm_of_nonneg (pow_pos a k).le]
    exact mul_le_of_le_one_right (pow_pos a k).le (bound _ _ _)
  have b₁ : ∑ k ∈ Finset.range w, f k = -r^(w-1) := by
    rw [Finset.sum_eq_single (w-1)]
    · have h : (↑(w-1:ℕ):ℤ) + 1 = (w:ℤ) := by omega
      simp only [f,h,first p,mul_neg_one]
    · intro k hk ne
      have l := Finset.mem_range.mp hk
      simp only [f,at_wall p e (by omega : (0:ℤ)<k+1) (by omega),mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  have b₂ : ∑' k : ℕ, f (k+w) = -r^w * ∑' k, f k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [f,pow_add,Nat.cast_add,add_right_comm (k:ℤ) (w:ℤ) 1,alternate p]
    ring
  have h := s.sum_add_tsum_nat_add w
  rw [b₁,b₂] at h
  convert s.hasSum using 1
  rw [neg_div',div_eq_iff (by positivity)]
  linarith only [h]

theorem summand (w : ℕ) (i : ℤ) (k : ℕ) : Integrable (term w i k) (law true) :=
  (PhysicalMix.term_integrable true k).mul_const _

theorem integral (w : ℕ) (i : ℤ) (k : ℕ) :
    (∫ p, term w i k p ∂law true) = kernel true (k+1) * bond w i (k+1) := by
  rw [representation,← integral_mul_const]
  rfl

theorem domination (w : ℕ) (i : ℤ) : Summable (fun k => ∫ p, ‖term w i k p‖ ∂law true) := by
  refine (kernel_sum true).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
  rw [representation]
  apply integral_mono_ae (summand w i k).norm (PhysicalMix.term_integrable true k)
  filter_upwards [valid true] with p v
  rw [term,norm_mul,Real.norm_of_nonneg (mul_pos v.1 (pow_pos v.2.1 k)).le]
  exact mul_le_of_le_one_right (mul_pos v.1 (pow_pos v.2.1 k)).le (bound _ _ _)

theorem ae (p : 0 < w) (e : wall w i) : (fun t => ∑' k, term w i k t) =ᵐ[law true] -value w := by
  filter_upwards [valid true] with t v
  have h := (series p e v.2.1 v.2.2).mul_left (amplitude true t)
  simp only [← mul_assoc,mul_neg,← mul_div_assoc] at h
  exact h.tsum_eq

theorem finite (p : 0 < w) : Integrable (value w) (law true) := by
  have h : wall w 0 := Or.inl (Int.zero_emod _)
  simpa only [neg_neg] using ((PlaneKernel.sum_integrable (summand w 0)
    (domination w 0)).congr (ae p h)).neg

theorem evaluate (p : 0 < w) (e : wall w i) :
    total w i = -(∫ t, value w t ∂law true) := by
  unfold total
  simp_rw [← integral]
  rw [integral_tsum_of_summable_integral_norm (summand w i) (domination w i),← integral_neg]
  exact integral_congr_ae (ae p e)

theorem endpoint (p : 2 ≤ w) (e : wall w i) (J : ℝ) : field w i J = line w := by
  have a : 0 < w := by omega
  rw [field,at_wall a e (by decide : (0:ℤ)<1) (by omega),evaluate a e,mul_zero,zero_sub,neg_neg]
  rfl

end Dipolar.WallSeries
