module

public import Dipolar.KernelBounds
public import Dipolar.WidthKernel

/-!
# Integrability and the accumulation threshold

Tonelli identifies the first weighted difference with ∑ K_n and the
total mass with ∑ n K_n, allowing infinite mass. These are exactly the
two quantities needed in the stationary width argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real
open Dipolar.Periodization Dipolar.PhysicalMix Dipolar.KernelBounds
open Dipolar.WidthKernel Dipolar.LineRigidity
namespace Dipolar.Moments

def weight (alt : Bool) (p : Space) := amplitude alt p / (1 - ratio alt p)^2
def D (alt : Bool) := widths (law alt) (weight alt) (ratio alt)
def first (alt : Bool) (n : ℕ) := (n+1:ℝ) * kernel alt (n+1)
def threshold := ∑' n, first true n

variable (alt : Bool)

theorem weight_measurable : Measurable (weight alt) :=
  (amplitude_measurable alt).div ((measurable_const.sub (ratio_measurable alt)).pow_const _)

theorem weighted_valid : ∀ᵐ p ∂law alt, 0 < weight alt p ∧ 0 < ratio alt p ∧ ratio alt p < 1 := by
  filter_upwards [valid alt] with p hp
  exact ⟨div_pos hp.1 (pow_pos (sub_pos.mpr hp.2.2) _),hp.2⟩

theorem transform (a : ℕ → ℝ) (f : Space → ℝ) (nn : ∀ n, 0 ≤ a n)
    (sum : ∀ᵐ p ∂law alt, HasSum (fun n => a n * (amplitude alt p * ratio alt p ^ n)) (f p)) :
    (∫⁻ p, ENNReal.ofReal (f p) ∂law alt) =
      ∑' n, ENNReal.ofReal (a n * kernel alt (n+1)) := by
  let g := fun n p => a n * (amplitude alt p * ratio alt p ^ n)
  have meas (n) : Integrable (g n) (law alt) := (PhysicalMix.term_integrable alt n).const_mul _
  have pos (n) (p) (hp : 0 < amplitude alt p ∧ 0 < ratio alt p ∧ ratio alt p < 1) :
      0 ≤ g n p := mul_nonneg (nn n) (mul_nonneg hp.1.le (pow_nonneg hp.2.1.le _))
  calc
    _ = ∫⁻ p, ∑' n, ENNReal.ofReal (g n p) ∂law alt := by
      apply lintegral_congr_ae
      filter_upwards [sum,valid alt] with p s h
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pos n p h) s.summable]
      exact congrArg ENNReal.ofReal s.tsum_eq.symm
    _ = ∑' n, ∫⁻ p, ENNReal.ofReal (g n p) ∂law alt :=
      lintegral_tsum fun n => (meas n).aemeasurable.ennreal_ofReal
    _ = _ := by
      refine tsum_congr fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (meas n) ((valid alt).mono (pos n))]
      simp only [g,integral_const_mul,← representation]

theorem first_difference :
    (∫⁻ p, ENNReal.ofReal (weight alt p * (1-ratio alt p)) ∂law alt) =
      ∑' n : ℕ, ENNReal.ofReal (kernel alt (n+1)) := by
  have h := transform alt (fun _ => 1) (fun p => weight alt p * (1-ratio alt p))
    (fun _ => zero_le_one) (by
      filter_upwards [valid alt] with p hp
      have e : weight alt p * (1-ratio alt p) = amplitude alt p * (1-ratio alt p)⁻¹ := by
        unfold weight
        have pos : 0 < 1-ratio alt p := sub_pos.mpr hp.2.2
        field_simp
      rw [e]
      simpa only [one_mul] using (hasSum_geometric_of_lt_one hp.2.1.le hp.2.2).mul_left
        (amplitude alt p))
  simpa only [one_mul] using h

theorem data : Data (law alt) (weight alt) (ratio alt) := by
  refine ⟨weight_measurable _,ratio_measurable _,weighted_valid _,?_⟩
  have hm : Measurable (fun p => weight alt p * (1-ratio alt p)) :=
    (weight_measurable alt).mul (measurable_const.sub (ratio_measurable alt))
  have pos := (weighted_valid alt).mono fun _ hp => mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.2.le)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable pos).mp
  rw [first_difference]
  exact (kernel_sum alt).tsum_ofReal_ne_top

theorem linear_series {x : ℝ} (p : 0 < x) (lt : x < 1) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*x^n) (1 / (1-x)^2) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖x‖ < 1 by rw [Real.norm_of_nonneg p.le]; exact lt)
  simpa using h

theorem mass :
    (∫⁻ p, ENNReal.ofReal (weight alt p) ∂law alt) =
      ∑' n, ENNReal.ofReal (first alt n) := by
  apply transform alt (fun n => n+1) _ (fun n => by positivity)
  filter_upwards [valid alt] with p hp
  have s := (linear_series hp.2.1 hp.2.2).mul_left (amplitude alt p)
  simp only [weight,← mul_div_assoc,mul_one] at s ⊢
  exact s.congr_fun (fun n => by ring)

theorem first_pos (n : ℕ) : 0 < first alt n :=
  mul_pos (by positivity) (kernel_pos alt n)

theorem staggered_moment : Summable (first true) := by
  have series := (linear_series (exp_pos (-π)) (exp_lt_one_iff.mpr (by linarith [pi_pos]))).summable
  apply (series.mul_left (kernel true 1)).of_nonneg_of_le (fun n => (first_pos true n).le)
  intro n
  unfold first
  rw [mul_left_comm (kernel true 1)]
  exact mul_le_mul_of_nonneg_left (staggered_decay n) (by positivity)

theorem ordinary_moment : ¬ Summable (first false) := by
  intro summ
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply summ.of_nonneg_of_le (fun n => by positivity)
  intro n
  have pn : 0 < (n:ℝ)+1 := by positivity
  rw [Nat.cast_add,Nat.cast_one,first]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ordinary_lower pn) pn.le)
  field_simp
  norm_num

theorem staggered_mass :
    (∫⁻ p, ENNReal.ofReal (weight true p) ∂law true) = ENNReal.ofReal threshold := by
  rw [mass,threshold,ENNReal.ofReal_tsum_of_nonneg (fun n => (first_pos true n).le) staggered_moment]

theorem ordinary_mass : (∫⁻ p, ENNReal.ofReal (weight false p) ∂law false) = ⊤ := by
  rw [mass]
  by_contra ne
  have h := ENNReal.summable_toReal ne
  exact ordinary_moment (h.congr fun n => ENNReal.toReal_ofReal (first_pos false n).le)

theorem threshold_pos : 0 < threshold :=
  (first_pos true 0).trans_le (staggered_moment.le_tsum 0 (fun n _ => (first_pos _ n).le))

def FinitePhase (alt : Bool) (J : ℝ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ widthEnergy (D alt) J h < 0 ∧
    ∀ k : ℕ, 0 < k → widthEnergy (D alt) J h ≤ widthEnergy (D alt) J k

theorem ordinary_finite {J : ℝ} (hj : 0 ≤ J) : FinitePhase false J :=
  ((data false).finite_phase_iff hj).mpr (ordinary_mass.symm ▸ ENNReal.ofReal_lt_top)

theorem staggered_iff {J : ℝ} (hj : 0 ≤ J) : FinitePhase true J ↔ J < threshold := by
  rw [FinitePhase,D,(data true).finite_phase_iff hj,staggered_mass]
  exact ENNReal.ofReal_lt_ofReal_iff threshold_pos

theorem crossing_order : StrictMono (crossing (D alt)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := ((data alt).shape n).2
  unfold crossing D
  push_cast
  have hh := mul_lt_mul_of_pos_left h (show 0 < (n:ℝ) + 1 by positivity)
  linarith only [hh]

end Dipolar.Moments
