module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# A uniform Poisson approximation on the real line
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Lattice.PoissonTest

def weight (t : ℝ) : ℝ := (1+t^2)⁻¹ / Real.pi

def kernel (y u x : ℝ) : ℝ := y / ((x-u)^2+y^2)

def smooth (f : ℝ → ℝ) (y x : ℝ) : ℝ :=
  ∫ t, weight t * f (x+y*t)

def Regular (f : ℝ → ℝ) : Prop :=
  UniformContinuous f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |f x| ≤ B

theorem compact_regular {f : ℝ → ℝ} (h : Continuous f) (c : HasCompactSupport f) :
    Regular f := by
  refine ⟨c.uniformContinuous_of_continuous h,?_⟩
  obtain ⟨B,b⟩ := h.bounded_above_of_compact_support c
  exact ⟨max B 0,le_max_right _ _,fun x => (Real.norm_eq_abs (f x) ▸ b x).trans (le_max_left _ _)⟩

private theorem weight_nonneg (t : ℝ) : 0 ≤ weight t := by unfold weight; positivity

private theorem weight_integrable : Integrable weight :=
  integrable_inv_one_add_sq.div_const _

private theorem weight_mass : (∫ t, weight t) = 1 := by
  unfold weight
  rw [integral_div,integral_univ_inv_one_add_sq]
  exact div_self Real.pi_ne_zero

private theorem smooth_integrable {f : ℝ → ℝ} (h : Regular f) (y x : ℝ) :
    Integrable (fun t => weight t * f (x+y*t)) := by
  obtain ⟨B,b,M⟩ := h.2
  apply (weight_integrable.const_mul B).mono'
  · apply Measurable.aestronglyMeasurable
    have hf := h.1.continuous
    unfold weight
    fun_prop
  · exact ae_of_all _ fun t => by
      rw [norm_mul,Real.norm_of_nonneg (weight_nonneg t),Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (M _) (weight_nonneg t)

/-- Uniform in the observation point, rather than only convergence
at a fixed point. -/
theorem uniform_approx {f : ℝ → ℝ} (h : Regular f) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo (0:ℝ) δ, ∀ x : ℝ, |smooth f y x - f x| ≤ ε := by
  obtain ⟨B,b,M⟩ := h.2
  obtain ⟨η,a,j⟩ := Metric.uniformContinuous_iff.mp h.1 (ε/2) (half_pos p)
  let s := ε/(8*(B+1))
  have z : 0 < s := by unfold s; positivity
  have left : Tendsto (fun T : ℝ => ∫ t in Iio (-T), weight t) atTop (𝓝 0) :=
    tendsto_integral_Iio_zero tendsto_neg_atTop_atBot
  have right : Tendsto (fun T : ℝ => ∫ t in Ioi T, weight t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have E : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧
      (∫ t in Iio (-T), weight t) < s ∧ (∫ t in Ioi T, weight t) < s := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      left.eventually (gt_mem_nhds z),right.eventually (gt_mem_nhds z)] with T t l r
    exact ⟨t,l,r⟩
  obtain ⟨T,k,l,r⟩ := E.exists
  let δ := η/(T+1)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro y v x
  let A := (Iio (-T)).indicator weight
  let C := (Ioi T).indicator weight
  have I : Integrable A := weight_integrable.indicator measurableSet_Iio
  have J : Integrable C := weight_integrable.indicator measurableSet_Ioi
  have fI : Integrable (fun t => weight t * f (x+y*t)) := smooth_integrable h y x
  have cI : Integrable (fun t => weight t * f x) := weight_integrable.mul_const _

  have eq : smooth f y x - f x = ∫ t, weight t*(f (x+y*t)-f x) := by
    simp only [smooth,mul_sub,integral_sub fI cI,integral_mul_const,weight_mass,one_mul]
  have bound (t : ℝ) : ‖weight t*(f (x+y*t)-f x)‖ ≤
      ε/2*weight t + 2*B*A t + 2*B*C t := by
    rw [norm_mul,Real.norm_of_nonneg (weight_nonneg t),Real.norm_eq_abs]
    have H : |f (x+y*t)-f x| ≤ 2*B := (abs_sub _ _).trans (by linarith [M (x+y*t),M x])
    by_cases L : t < -T
    · have e : A t = weight t := indicator_of_mem L _
      have n : 0 ≤ C t := indicator_nonneg (fun _ _ => weight_nonneg _) _
      rw [e]
      nlinarith only [mul_le_mul_of_nonneg_left H (weight_nonneg t),
        mul_nonneg (half_pos p).le (weight_nonneg t),mul_nonneg (by positivity : 0 ≤ 2*B) n]
    by_cases R : T < t
    · have e : C t = weight t := indicator_of_mem R _
      have n : 0 ≤ A t := indicator_nonneg (fun _ _ => weight_nonneg _) _
      rw [e]
      nlinarith only [mul_le_mul_of_nonneg_left H (weight_nonneg t),
        mul_nonneg (half_pos p).le (weight_nonneg t),mul_nonneg (by positivity : 0 ≤ 2*B) n]
    have K : |t| ≤ T := abs_le.mpr ⟨le_of_not_gt L,le_of_not_gt R⟩
    have u : y*(T+1) < η := (lt_div_iff₀ (by positivity : 0 < T+1)).mp v.2
    have D : dist (x+y*t) x < η := by
      rw [Real.dist_eq,show x+y*t-x = y*t by ring,abs_mul,abs_of_pos v.1]
      exact (mul_le_mul_of_nonneg_left K v.1.le).trans_lt (by linarith [v.1])
    have e := j D
    rw [Real.dist_eq] at e
    have m : A t = 0 := indicator_of_notMem L _
    have n : C t = 0 := indicator_of_notMem R _
    rw [m,n]
    simp only [mul_zero,add_zero]
    rw [mul_comm (weight t)]
    exact mul_le_mul_of_nonneg_right e.le (weight_nonneg t)
  rw [eq,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((weight_integrable.const_mul (ε/2)).add (I.const_mul (2*B)) |>.add (J.const_mul (2*B)))
      (ae_of_all _ bound)).trans ?_
  change (∫ t, ε/2*weight t + 2*B*A t + 2*B*C t) ≤ ε
  have L : Integrable (fun t => ε/2*weight t + 2*B*A t) :=
    (weight_integrable.const_mul (ε/2)).add (I.const_mul (2*B))
  rw [integral_add L (J.const_mul (2*B)),
    integral_add (weight_integrable.const_mul (ε/2)) (I.const_mul (2*B)),
    integral_const_mul,integral_const_mul,integral_const_mul,weight_mass,mul_one,
    show (∫ t, A t) = ∫ t in Iio (-T), weight t from integral_indicator measurableSet_Iio,
    show (∫ t, C t) = ∫ t in Ioi T, weight t from integral_indicator measurableSet_Ioi]
  have U : 2*B*s ≤ ε/4 := by
    dsimp [s]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 8*(B+1))]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left l.le (by positivity : 0 ≤ 2*B),
    mul_le_mul_of_nonneg_left r.le (by positivity : 0 ≤ 2*B)]

theorem physical_integral (f : ℝ → ℝ) {y : ℝ} (p : 0 < y) (x : ℝ) :
    smooth f y x = (∫ u, kernel y u x * f u) / Real.pi := by
  let F := fun u => kernel y u x * f u
  have Q := Measure.integral_comp_mul_left (fun u => F (x+u)) y
  rw [smul_eq_mul,abs_of_pos (inv_pos.mpr p),integral_add_left_eq_self] at Q
  have A : (∫ u, F u) = y * ∫ t, F (x+y*t) := by
    rw [Q,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  change smooth f y x = (∫ u, F u) / Real.pi
  rw [A,← integral_const_mul,← integral_div]
  unfold smooth
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    simp only [weight,kernel,F]
    field_simp [p.ne',Real.pi_ne_zero,show 1+t^2 ≠ 0 by positivity,
      show (x-(x+y*t))^2+y^2 ≠ 0 by positivity]
    ring)

end Lattice.PoissonTest
