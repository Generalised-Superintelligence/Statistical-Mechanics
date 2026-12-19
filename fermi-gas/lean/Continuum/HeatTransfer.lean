module

public import Continuum.Cosine
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian averaging of a translation deficit

Averaging a displacement by a Gaussian increment, then subtracting
the same average at zero, is exactly Gaussian damping on the other
side of the Fourier pairing. The loss at zero controls the tails.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Continuum.Cosine
namespace Continuum.HeatTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}

def blur (μ : Measure E) (δ : ℝ) (y : E) :=
  ∫ z, deficit μ (y + δ • z) ∂stdGaussian E

def damped (μ : Measure E) (δ : ℝ) (y : E) :=
  ∫ x, heat δ x * cost x y ∂μ

def tail (μ : Measure E) (δ : ℝ) := ∫ x, 1 - heat δ x ∂μ

theorem moment_one :
    Integrable (fun z => ‖z‖) (stdGaussian E) :=
  Integrable.norm IsGaussian.integrable_id

theorem moment_two :
    Integrable (fun z => ‖z‖^2) (stdGaussian E) := by
  simpa using (IsGaussian.memLp_id (stdGaussian E) 2 (by norm_num)).integrable_norm_rpow
    (by norm_num) (by norm_num)

theorem entry (x y : E) (δ : ℝ) :
    ∫ z, cost x (y+δ • z) ∂stdGaussian E = 1 - cos ⟪x,y⟫ * heat δ x := by
  have e (z : E) : ⟪x,y+δ • z⟫ = ⟪x,y⟫ + ⟪z,δ • x⟫ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm x z]
  simp only [cost,e]
  rw [integral_sub (integrable_const _)
    (bounded (by fun_prop) (fun _ => abs_cos_le_one _)),gaussian]
  simp

theorem finite_blur (μ : Measure E) [IsFiniteMeasure μ] (δ : ℝ) (y : E) :
    Integrable (fun z => deficit μ (y + δ • z)) (stdGaussian E) :=
  bounded ((Cosine.limit μ).comp (continuous_const.add
    (continuous_const.smul continuous_id))).measurable fun _ => cap μ _

theorem transform (μ : Measure E) [IsFiniteMeasure μ] (δ : ℝ) (y : E) :
    blur μ δ y = ∫ x, 1 - cos ⟪x,y⟫ * heat δ x ∂μ := by
  have s : Integrable (fun p : E × E => cost p.2 (y+δ • p.1)) ((stdGaussian E).prod μ) :=
    bounded (by unfold cost; fun_prop) (fun _ => amount _ _)
  rw [blur]
  unfold deficit
  rw [integral_integral_swap s]
  simp only [entry]

theorem at_zero (μ : Measure E) [IsFiniteMeasure μ] (δ : ℝ) :
    blur μ δ 0 = tail μ δ := by
  simp [transform,tail]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem tail_int (μ : Measure E) [IsFiniteMeasure μ] (δ : ℝ) :
    Integrable (fun x => 1 - heat δ x) μ :=
  (integrable_const _).sub (integrable_heat μ δ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem small (δ : ℝ) (x y : E) : |heat δ x * cost x y| ≤ 2 := by
  rw [abs_mul,abs_of_pos (positive δ x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (le_one δ x)).trans (amount x y)

omit [FiniteDimensional ℝ E] in
theorem int (μ : Measure E) [IsFiniteMeasure μ] (δ : ℝ) (y : E) :
    Integrable (fun x => heat δ x * cost x y) μ :=
  bounded (by unfold heat cost; fun_prop) (fun _ => small ..)

theorem transfer (μ : Measure E) [IsFiniteMeasure μ] (δ : ℝ) (y : E) :
    damped μ δ y = blur μ δ y - blur μ δ 0 := by
  rw [at_zero,transform]
  have z : Integrable (fun x => 1 - cos ⟪x,y⟫ * heat δ x) μ := by
    refine (integrable_const _).sub (bounded (K := 1) (by unfold heat; fun_prop) fun x => ?_)
    rw [abs_mul,abs_of_pos (positive δ x)]
    exact (mul_le_of_le_one_left (positive δ x).le (abs_cos_le_one _)).trans (le_one δ x)
  rw [tail,← integral_sub z (tail_int μ δ)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by unfold cost; ring

theorem upper {C : ℝ} (h : ∀ y, deficit μ y ≤ C*‖y‖) (p : 0 ≤ δ) :
    tail μ δ ≤ (C * ∫ z, ‖z‖ ∂stdGaussian E)*δ := by
  rw [← at_zero,blur]
  have q (z : E) : deficit μ (0 + δ • z) ≤ (C*δ)*‖z‖ := by
    simpa only [zero_add,norm_smul_of_nonneg p,mul_assoc] using h (δ • z)
  apply le_trans (integral_mono (finite_blur μ δ 0)
    (moment_one.const_mul (C*δ)) q)
  rw [integral_const_mul]
  exact le_of_eq (by ring)

theorem finite_both (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r δ : ℝ) :
    Integrable (fun p : E × E => heat δ p.2 * cost p.2 (r • p.1)) (μ.prod ν) :=
  bounded (by apply Continuous.measurable; unfold cost heat; fun_prop) fun _ => small ..

theorem dual (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r δ : ℝ) :
    ∫ x, damped ν δ (r • x) ∂μ = ∫ y, heat δ y * deficit μ (r • y) ∂ν := by
  unfold damped
  rw [integral_integral_swap (finite_both μ ν r δ)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [deficit,swap y,integral_const_mul]

end Continuum.HeatTransfer
