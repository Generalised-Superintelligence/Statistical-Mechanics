module

public import Dipolar.RunLength

/-!
# Progressions in the ordinary kernel

K(w) is the total line interaction at the positive multiples of w.
Its zero Fourier mode is the Basel sum divided by the squared width.
The same computation supplies the total and the alternating line sums.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Dipolar.PhysicalMix Dipolar.KernelBounds Dipolar.ZeroMode
open Dipolar.EdgeMean (mean weighted)
open Dipolar.EdgeAverage (Average)
open Dipolar.Periodization (kernel)
open Dipolar.FirstBand (s)
namespace Dipolar.HarmonicLine

def block (w : ℕ) (r : ℝ) := r^(w-1) / (1-r^w)
def K (w : ℕ) := mean (block w)
def order (w k : ℕ) := w-1+w*k
def term (w k : ℕ) (t : Space) := amplitude false t * ratio false t ^ order w k

variable {w : ℕ}

theorem geometric (a : 0 < w) {r : ℝ} (p : 0 < r) (u : r < 1) :
    HasSum (fun k => r ^ order w k) (block w r) := by
  have g := (hasSum_geometric_of_lt_one (pow_pos p w).le (pow_lt_one₀ p.le u a.ne')).mul_left
    (r^(w-1))
  simpa only [block,order,pow_add,pow_mul,div_eq_mul_inv] using g

theorem valid_series (a : 0 < w) :
    (fun t => ∑' k, term w k t) =ᵐ[law false] weighted (block w) := by
  filter_upwards [valid false] with t v
  exact ((geometric a v.2.1 v.2.2).mul_left (amplitude false t)).tsum_eq

theorem norm_term (w k : ℕ) :
    (fun t => ‖term w k t‖) =ᵐ[law false] term w k := by
  filter_upwards [valid false] with t v
  exact norm_of_nonneg (mul_nonneg v.1.le (pow_nonneg v.2.1.le _))

theorem summable (a : 0 < w) :
    Summable (fun k => kernel false ((order w k:ℝ)+1)) := by
  exact (kernel_sum false).comp_injective (show Function.Injective (order w) by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left a (Nat.add_left_cancel e))

theorem integrable (a : 0 < w) : Integrable (weighted (block w)) (law false) := by
  have t : Summable (fun k => ∫ p, ‖term w k p‖ ∂law false) := by
    exact (summable a).congr (fun k => (representation false _).trans
      (integral_congr_ae (norm_term w k).symm))
  exact (PlaneKernel.sum_integrable (fun k => term_integrable false (order w k)) t).congr
    (valid_series a)

theorem represents (a : 0 < w) : Average (block w) (K w) := ⟨integrable a,rfl⟩

theorem total : K 1 = ∑' k : ℕ, kernel false (k+1) := by
  have t : Summable (fun k => ∫ p, ‖term 1 k p‖ ∂law false) := by
    exact (summable (by decide : 0 < 1)).congr (fun k => (representation false _).trans
      (integral_congr_ae (norm_term 1 k).symm))
  rw [K,mean,← integral_congr_ae (valid_series (by decide : 0 < 1)),
    ← integral_tsum_of_summable_integral_norm (F := term 1) (fun k => term_integrable false (order 1 k)) t]
  apply tsum_congr
  intro k
  simpa [term,order] using (representation false k).symm

theorem basel (a : 0 < w) :
    HasSum (fun k => 2/((order w k:ℝ)+1)^2) (π^2/(3*w^2)) := by
  have b : HasSum (fun k : ℕ => 1/(↑(k+1:ℕ):ℝ)^2) (π^2/6) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 1).mpr (by simpa using hasSum_zeta_two)
  convert b.mul_left (2/(w:ℝ)^2) using 1
  · ext k
    have e : (order w k:ℝ)+1 = w*(↑(k+1:ℕ):ℝ) := by
      exact_mod_cast show order w k+1 = w*(k+1) by rw [Nat.mul_add,Nat.mul_one,order]; omega
    rw [e,mul_pow]
    ring
  · ring

theorem main (a : 0 < w) :
    (∫ p in central, weighted (block w) p ∂law false) = π^2/(3*w^2) := by
  have c (k : ℕ) : (∫ p in central, term w k p ∂law false) = 2/((order w k:ℝ)+1)^2 :=
    (power (order w k)).2
  have t : Summable (fun k => ∫ p in central, ‖term w k p‖ ∂law false) := by
    exact (basel a).summable.congr (fun k => (c k).symm.trans
      (integral_congr_ae (ae_restrict_of_ae (norm_term w k).symm)))
  rw [← integral_congr_ae (ae_restrict_of_ae (valid_series a)),
    ← integral_tsum_of_summable_integral_norm (F := term w) (fun k => (term_integrable false (order w k)).integrableOn) t]
  simp_rw [c]
  exact (basel a).tsum_eq

theorem residue (a : 0 < w) :
    (∫ p in centralᶜ, weighted (block w) p ∂law false) = K w - π^2/(3*w^2) := by
  rw [setIntegral_compl ZeroMode.measurable (integrable a),main a,K,mean]

theorem line (a : 0 < w) : RunSeries.line w = 4 * (K w - 2*K (2*w)) := by
  have g := (represents a).sub ((represents (show 0 < 2*w by omega)).times 2)
  rw [RunSeries.line,← g.2,mean]
  congr 1
  apply integral_congr_ae
  filter_upwards [valid false] with t v
  obtain ⟨b,p,u⟩ := v
  have l : 0 < 1 - ratio false t ^ w := sub_pos.mpr (pow_lt_one₀ p.le u a.ne')
  have h : 0 < 1 - (ratio false t ^ w)^2 := sub_pos.mpr (by
    exact pow_lt_one₀ (pow_pos p _).le (by linarith) (by decide))
  rw [RunSeries.value,weighted,block,block,show 2*w-1 = w-1+w by omega,pow_add,
    Nat.mul_comm 2 w,pow_mul]
  field_simp
  ring

end Dipolar.HarmonicLine
