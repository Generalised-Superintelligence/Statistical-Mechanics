module

public import Dipolar.SpinEnergy
public import Dipolar.WallAverage
public import Dipolar.Moments

/-!
# From geometric interactions to physical correlations

The relative correlation at separation zero vanishes. We index the
physical interaction at n+1 so that extracting a single power of the
geometric ratio introduces no singular factor in the mixing measure.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.WidthKernel
open Dipolar.Periodization Dipolar.PhysicalMix Dipolar.KernelBounds Dipolar.Moments
namespace Dipolar.LineSeries

variable {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Ω) (s : Ω → Bool) (μ : Measure Ω)

def centered (n : ℕ) (y : Ω) := spin s y * spin s (T^[n] y) - 1

def correlation (n : ℕ) := ∫ y, centered T s n y ∂μ

def generating (c : ℕ → ℝ) (q : ℝ) := ∑' n : ℕ, q ^ n * c (n+1)

/-- Rigidity on the induced wall system. -/
def Rigid : Prop :=
  ∀ᵐ y ∂μ.restrict (wall T s), ∀ n : ℕ,
    returnTime T (wall T s) ((nextWall T (wall T s))^[n] y) = returnTime T (wall T s) y

omit [MeasurableSpace Ω] in
theorem centered_bound (n : ℕ) (y : Ω) : ‖centered T s n y‖ ≤ 2 := by
  unfold centered spin
  split <;> split <;> norm_num

theorem zero : correlation T s μ 0 = 0 := by
  have h : centered T s 0 = fun _ => 0 := by
    ext y
    simp only [centered,iterate_zero_apply,spin]
    by_cases h : s y = true <;> norm_num [h]
  rw [correlation,h,integral_zero]

variable [IsProbabilityMeasure μ]

theorem correlation_bound (n : ℕ) : ‖correlation T s μ n‖ ≤ 2 := by
  simpa only [probReal_univ,mul_one] using! norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall (centered_bound T s n))

variable {T s μ} {q : ℝ}

theorem centered_integrable (mt : Measurable T) (ms : Measurable s)
    (n : ℕ) : Integrable (centered T s n) μ := by
  have spin_m : Measurable (spin s) := measurable_const.piecewise
    (measurableSet_eq_fun ms measurable_const) measurable_const
  exact (integrable_const (2:ℝ)).mono'
    ((spin_m.mul (spin_m.comp (mt.iterate n))).sub measurable_const).aestronglyMeasurable
    (Eventually.of_forall (centered_bound T s n))

theorem generating_identity (mt : Measurable T) (ms : Measurable s)
    (p : 0 < q) (u : q < 1) :
    (∫ y, ∑' n : ℕ, q ^ n * centered T s n y ∂μ) = q * generating (correlation T s μ) q := by
  have s₀ := (summable_geometric_of_lt_one p.le u).mul_right 2
  have bound (n) (y) : ‖q ^ n * centered T s n y‖ ≤ q ^ n * 2 := by
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg p.le _)]
    exact mul_le_mul_of_nonneg_left (centered_bound T s n y) (pow_nonneg p.le _)
  have s₁ : Summable (fun n : ℕ => ∫ y, ‖q ^ n * centered T s n y‖ ∂μ) := by
    apply s₀.of_norm_bounded
    intro n
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun y => ‖q ^ n * centered T s n y‖) (C := q^n*2)
      (Eventually.of_forall fun y => by rw [norm_norm]; exact bound n y)
    rwa [probReal_univ,mul_one] at h
  have s₂ : Summable (fun n : ℕ => q ^ n * correlation T s μ n) := by
    refine s₀.of_norm_bounded fun n => ?_
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg p.le _)]
    exact mul_le_mul_of_nonneg_left (correlation_bound T s μ n) (pow_nonneg p.le _)
  rw [← integral_tsum_of_summable_integral_norm
    (fun n => (centered_integrable mt ms n).const_mul _) s₁]
  simp_rw [integral_const_mul]
  change (∑' n : ℕ, q^n * correlation T s μ n) = _
  rw [s₂.tsum_eq_zero_add,zero,mul_zero,zero_add,generating,← tsum_mul_left]
  exact tsum_congr fun n => by rw [pow_succ]; ring

theorem run_comparison (pres : MeasurePreserving T μ μ) (emb : MeasurableEmbedding T)
    (ms : Measurable s) (p : 0 < q) (u : q < 1) :
    let h := returnTime T (wall T s)
    let ref := -2 / (1-q)^2 * ∫ y in wall T s, profile q (h y) ∂μ
    let obs := generating (correlation T s μ) q
    ref ≤ obs ∧ (ref = obs ↔ Rigid T s μ) := by
  intro h ref obs
  have eq (y) : 2 * (1 / (1 + q ^ h y)) - 1 = profile q (h y) := by
    unfold profile
    field_simp
    ring
  have a := sharp_spin_bound pres emb ms p u
  dsimp only at a
  have E := generating_identity (μ := μ) pres.measurable ms p u
  unfold centered at E
  unfold h at eq
  simp_rw [eq,E] at a
  rw [← mul_le_mul_iff_right₀ p,← mul_right_inj' p.ne']
  unfold ref obs Rigid h
  rw [← mul_assoc,show q * (-2/(1-q)^2) = -2*q/(1-q)^2 by ring]
  exact a

variable (alt : Bool) {c : ℕ → ℝ}

def measured (alt : Bool) (c : ℕ → ℝ) (p : Space) :=
  amplitude alt p * generating c (ratio alt p)

theorem measured_integrable (bound : ∀ n, ‖c n‖ ≤ 2) :
    Integrable (measured alt c) (law alt) := by
  have a := amplitude_measurable alt
  have r := ratio_measurable alt
  have m : Measurable (measured alt c) := by
    unfold measured generating
    exact a.mul (Measurable.tsum fun _ => (r.pow_const _).mul measurable_const)
  apply ((data alt).finite.mul_const (2:ℝ)).mono' m.aestronglyMeasurable
  filter_upwards [valid alt] with p hp
  have le (n : ℕ) : ‖ratio alt p ^ n * c (n+1)‖ ≤ ratio alt p ^ n * 2 := by
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hp.2.1.le _)]
    exact mul_le_mul_of_nonneg_left (bound _) (pow_nonneg hp.2.1.le _)
  have sum := summable_geometric_of_lt_one hp.2.1.le hp.2.2
  have s₀ := (sum.mul_right 2).of_norm_bounded le
  rw [measured,norm_mul,Real.norm_of_nonneg hp.1.le,generating]
  have g := (norm_tsum_le_tsum_norm s₀.norm).trans (s₀.norm.tsum_le_tsum le (sum.mul_right _))
  rw [tsum_mul_right,tsum_geometric_of_lt_one hp.2.1.le hp.2.2] at g
  refine (mul_le_mul_of_nonneg_left g hp.1.le).trans_eq ?_
  have h := sub_pos.mpr hp.2.2
  unfold weight
  field_simp

theorem measured_integral (bound : ∀ n, ‖c n‖ ≤ 2) :
    (∫ p, measured alt c p ∂law alt) = ∑' n : ℕ, kernel alt (n+1) * c (n+1) := by
  let f := fun (n : ℕ) p => amplitude alt p * ratio alt p ^ n * c (n+1)
  have int (n) : Integrable (f n) (law alt) := (PhysicalMix.term_integrable alt n).mul_const _
  have s : Summable (fun n : ℕ => ∫ p, ‖f n p‖ ∂law alt) := by
    apply ((kernel_sum alt).mul_right (2:ℝ)).of_nonneg_of_le
    · intro n
      exact integral_nonneg fun _ => norm_nonneg _
    intro n
    rw [representation,← integral_mul_const]
    refine integral_mono_ae (int n).norm ((PhysicalMix.term_integrable alt n).mul_const _) ?_
    filter_upwards [valid alt] with p h
    have pos := mul_nonneg h.1.le (pow_nonneg h.2.1.le n)
    unfold f
    rw [norm_mul,Real.norm_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left (bound _) pos
  have eq (p : Space) : measured alt c p = ∑' n, f n p := by
    unfold measured generating f
    simp_rw [← tsum_mul_left,mul_assoc]
  simp_rw [eq]
  rw [← integral_tsum_of_summable_integral_norm int s]
  simp_rw [f,integral_mul_const,← representation]

end Dipolar.LineSeries
