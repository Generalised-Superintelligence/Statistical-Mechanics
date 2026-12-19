module

public import Dipolar.Periodization
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive geometric mixture for the two physical interactions

The variables are a continuous coordinate x and a period index j.
The second pulse is read at u = x + shift + j. Both coordinates must
be positive. The ratio exp(-2π(x+u)) is then strictly between zero and
one. In the staggered case x+u is at least one half.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory Asymptotics TopologicalSpace
open Dipolar.Wave Dipolar.Periodization
namespace Dipolar.PhysicalMix

abbrev Space := ℝ × ℤ

def base : Measure Space := volume.prod Measure.count

def other (alt : Bool) (p : Space) : ℝ := p.1 + shift alt + p.2

def region (alt : Bool) := {p : Space | 0 < p.1 ∧ 0 < other alt p}

def law (alt : Bool) := base.restrict (region alt)

def density (alt : Bool) (n : ℝ) (p : Space) :=
  pulse n (other alt p) * pulse n p.1

def ratio (alt : Bool) (p : Space) :=
  exp (-(2*π) * (other alt p + p.1))

def amplitude (alt : Bool) (p : Space) := density alt 1 p / scale

variable (alt : Bool)

theorem other_continuous : Continuous (other alt) := by unfold other; fun_prop

theorem region_measurable : MeasurableSet (region alt) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const (other_continuous _).measurable)

instance : SigmaFinite (law alt) := by unfold law base; infer_instance

theorem density_continuous (n : ℝ) : Continuous (density alt n) :=
  ((continuous_pulse n).comp (other_continuous alt)).mul ((continuous_pulse n).comp continuous_fst)

theorem ratio_measurable : Measurable (ratio alt) := by unfold ratio other; fun_prop

theorem amplitude_measurable : Measurable (amplitude alt) :=
  ((density_continuous alt 1).div_const _).measurable

theorem pulse_sum {n : ℝ} (hn : 0 < n) (x : ℝ) : Summable (fun j : ℤ => pulse n (x+j)) := by
  let f : C(ℝ,ℂ) := ⟨wave n,continuous_wave n⟩
  let K : Compacts ℝ := ⟨{x},isCompact_singleton⟩
  have h := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
    ((isBigO_norm_restrict_cocompact f (by norm_num : (0:ℝ)<2) (wave_decay hn) K).comp_tendsto
      Int.tendsto_coe_cofinite)
  refine h.of_norm_bounded fun j => ?_
  rw [← Complex.norm_real]
  exact ((f.comp (ContinuousMap.addRight j)).restrict K).norm_coe_le_norm ⟨x,rfl⟩

theorem density_nonneg (n : ℝ) (p : Space) : 0 ≤ density alt n p :=
  mul_nonneg (pulse_nonneg _ _) (pulse_nonneg _ _)

theorem fiber_integrable {n : ℝ} (hn : 0 < n) (x : ℝ) :
    Integrable (fun j => density alt n (x,j)) Measure.count :=
  integrable_count_iff.mpr (((pulse_sum hn (x+shift alt)).mul_right (pulse n x)).norm)

theorem fiber_integral {n : ℝ} (hn : 0 < n) (x : ℝ) :
    (∫ j, density alt n (x,j) ∂Measure.count) = overlap alt n x := by
  rw [integral_countable (fiber_integrable alt hn x)]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,
    density,other,overlap,tsum_mul_right]

theorem density_integrable {n : ℝ} (hn : 0 < n) : Integrable (density alt n) base := by
  apply (integrable_prod_iff (density_continuous alt n).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fiber_integrable alt hn),?_⟩
  simp_rw [Real.norm_of_nonneg (density_nonneg alt n _),fiber_integral alt hn]
  exact overlap_integrable alt hn

theorem density_integral {n : ℝ} (hn : 0 < n) :
    (∫ p, density alt n p ∂law alt) = scale * kernel alt n := by
  unfold law
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,base,integral_prod _ (density_integrable alt hn)]
  · simp_rw [fiber_integral alt hn]
    exact kernel_eq alt hn
  · intro p h
    by_cases x : 0 < p.1
    · have y : other alt p ≤ 0 := le_of_not_gt fun hy => h ⟨x,hy⟩
      rw [density,pulse_zero n y,zero_mul]
    · rw [density,pulse_zero n (le_of_not_gt x),mul_zero]

theorem valid : ∀ᵐ p ∂law alt, 0 < amplitude alt p ∧ 0 < ratio alt p ∧ ratio alt p < 1 := by
  filter_upwards [ae_restrict_mem (μ := base) (region_measurable alt)] with p h
  obtain ⟨x,y⟩ := h
  refine ⟨div_pos ?_ scale_pos,exp_pos _,exp_lt_one_iff.mpr ?_⟩
  · unfold density pulse
    exact mul_pos (mul_pos (sqrt_pos.mpr y) (exp_pos _)) (mul_pos (sqrt_pos.mpr x) (exp_pos _))
  · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (add_pos y x)

theorem density_factor (n : ℕ) (p : Space) :
    amplitude alt p * ratio alt p ^ n = density alt (n+1) p / scale := by
  unfold amplitude density ratio pulse
  rw [← Real.exp_nat_mul]
  simp only [div_mul_eq_mul_div,mul_one]
  congr 1
  have factor (x : ℝ) : Real.exp (-(2*π*(n+1)) * x) =
      Real.exp (-(2*π) * x) * Real.exp (n * (-(2*π) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [factor,factor,show (n:ℝ) * (-(2*π) * (other alt p + p.1)) =
    n * (-(2*π) * other alt p) + n * (-(2*π) * p.1) by ring, Real.exp_add]
  ring

theorem term_integrable (n : ℕ) :
    Integrable (fun p => amplitude alt p * ratio alt p ^ n) (law alt) := by
  simp_rw [density_factor]
  exact ((density_integrable alt (show 0 < (n:ℝ)+1 by positivity)).div_const scale).restrict

theorem representation (n : ℕ) :
    kernel alt (n+1) = ∫ p, amplitude alt p * ratio alt p ^ n ∂law alt := by
  simp_rw [density_factor]
  rw [integral_div,density_integral alt (by positivity),mul_div_cancel_left₀ _ scale_pos.ne']

end Dipolar.PhysicalMix
