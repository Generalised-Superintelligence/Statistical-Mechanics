module

public import Continuum.ScaleDifference
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.LinearCombination

/-!
# Translation deficits as cosine integrals

The same argument will apply to Lebesgue Fourier densities and
discrete spectral weights. All measures in this file are positive
finite measures. Differences are taken after integration.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
namespace Continuum.Cosine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def cost (x y : E) := 1 - cos ⟪x,y⟫
def deficit (μ : Measure E) (y : E) := ∫ x, cost x y ∂μ
def heat (δ : ℝ) (x : E) := exp (- (δ^2 * ‖x‖^2) / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem amount (x y : E) : |cost x y| ≤ 2 := by
  rw [cost,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  linarith only [neg_one_le_cos ⟪x,y⟫]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem swap (x y : E) (r : ℝ) : cost x (r • y) = cost y (r • x) := by
  simp only [cost,real_inner_smul_right,real_inner_comm x y]

theorem bounded {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {f : α → ℝ} {K : ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ K) : Integrable f ρ :=
  (integrable_const K).mono' m.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact b x)

omit [FiniteDimensional ℝ E] in
theorem finite (μ : Measure E) [IsFiniteMeasure μ] (y : E) :
    Integrable (fun x => cost x y) μ :=
  bounded (by unfold cost; fun_prop) (fun x => amount x y)

omit [FiniteDimensional ℝ E] in
theorem limit (μ : Measure E) [IsFiniteMeasure μ] : Continuous (deficit μ) := by
  apply continuous_of_dominated (bound := fun _ => (2:ℝ))
  · intro y
    exact (finite μ y).aestronglyMeasurable
  · exact fun y => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact amount x y
  · exact integrable_const _
  · exact ae_of_all _ fun x => by unfold cost; fun_prop

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem zero (μ : Measure E) : deficit μ 0 = 0 := by simp [deficit,cost]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem cap (μ : Measure E) [IsFiniteMeasure μ] (y : E) :
    |deficit μ y| ≤ 2 * μ.real Set.univ := by
  rw [deficit,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact amount x y)

omit [FiniteDimensional ℝ E] in
theorem integral (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r : ℝ) :
    Integrable (fun x => deficit ν (r • x)) μ :=
  bounded ((limit ν).comp (continuous_const.smul continuous_id)).measurable
    (fun _ => cap ν _)

theorem gaussian (x : E) (δ t : ℝ) :
    ∫ z, cos (t + ⟪z,δ • x⟫) ∂stdGaussian E = cos t * heat δ x := by
  let f := fun z : E => Complex.exp ((t + ⟪z,δ • x⟫ : ℝ) * Complex.I)
  have h : Integrable f (stdGaussian E) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop) (ae_of_all _ fun z => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have a : ∫ z, f z ∂stdGaussian E =
      Complex.exp (t * Complex.I) * (heat δ x:ℂ) := by
    have c : (heat δ x:ℂ) = charFun (stdGaussian E) (δ • x) := by
      rw [charFun_stdGaussian,heat,Complex.ofReal_exp,norm_smul,Real.norm_eq_abs,
        ← Complex.ofReal_pow,mul_pow,sq_abs]
      push_cast
      rfl
    rw [c,charFun_apply,← integral_const_mul]
    simp only [f,Complex.ofReal_add,add_mul,Complex.exp_add]
  have r := integral_re h
  rw [a] at r
  simpa only [f,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using r

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem positive (δ : ℝ) (x : E) : 0 < heat δ x := exp_pos _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem le_one (δ : ℝ) (x : E) : heat δ x ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem paid (δ : ℝ) (x : E) :
    heat δ x * (δ^2 * ‖x‖^2) ≤ 2*(1-heat δ x) := by
  have p := mul_le_mul_of_nonneg_left (add_one_le_exp (δ^2 * ‖x‖^2/2)) (positive δ x).le
  have e : heat δ x * exp (δ^2 * ‖x‖^2/2) = 1 := by
    rw [heat,← exp_add]
    ring_nf
    exact exp_zero
  linarith only [p,e]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_heat (μ : Measure E) [IsFiniteMeasure μ] (δ : ℝ) :
    Integrable (heat δ) μ :=
  bounded (by unfold heat; fun_prop) fun x =>
    (abs_of_pos (positive δ x)).le.trans (le_one δ x)

end Continuum.Cosine
