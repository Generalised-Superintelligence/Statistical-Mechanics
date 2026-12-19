module

public import Continuum.Cusp

/-!
# A positive approximation of the tangent deficit

An exponentially damped first moment is linear in the angular measure.
It differs by at most a bounded amount from the Cauchy line probe.
Their logarithmic growth rates therefore coincide.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.CauchyPair Continuum.HeatTransfer
namespace Continuum.SpectralMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [IsFiniteMeasure μ] {K R : ℝ}

def weight (R : ℝ) (x : E) := heat R⁻¹ x * ‖x‖

def moment (μ : Measure E) (R : ℝ) (y : E) :=
  ∫ x, heat R⁻¹ x * |⟪x,y⟫| ∂μ

def poisson (R : ℝ) (x y : E) :=
  R * (1 - exp (-(R⁻¹ * |⟪x,y⟫|)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_range (p : 0 < R) (x : E) : 0 ≤ weight R x ∧ weight R x ≤ R := by
  have h := positive R⁻¹ x
  refine ⟨mul_nonneg h.le (norm_nonneg _),?_⟩
  have t := mul_le_mul_of_nonneg_left (sq_nonneg (R⁻¹*‖x‖-1)) h.le
  have b : heat R⁻¹ x * (R⁻¹*‖x‖) ≤ 1 := by
    rw [sub_sq,mul_pow] at t
    linarith only [paid R⁻¹ x,t,h]
  rw [mul_left_comm,← weight] at b
  exact (inv_mul_le_iff₀ p).mp b |>.trans_eq (mul_one _)

omit [FiniteDimensional ℝ E] in
theorem finite_moment (μ : Measure E) [IsFiniteMeasure μ] (p : 0 < R) (y : E) :
    Integrable (fun x => heat R⁻¹ x * |⟪x,y⟫|) μ := by
  refine Continuum.Cosine.bounded (by apply Continuous.measurable; unfold heat; fun_prop)
    (K := R*‖y‖) fun x => ?_
  have u := positive R⁻¹ x
  rw [abs_of_nonneg (mul_nonneg u.le (abs_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) u.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (weight_range p x).2 (norm_nonneg y))

omit [FiniteDimensional ℝ E] in
theorem finite_poisson (μ : Measure E) [IsFiniteMeasure μ] (p : 0 < R) (y : E) :
    Integrable (fun x => poisson R x y) μ := by
  refine Continuum.Cosine.bounded (by apply Continuous.measurable; unfold poisson; fun_prop)
    (K := R) fun x => ?_
  have h := ExponentialChord.bounds (mul_nonneg (inv_pos.mpr p).le (abs_nonneg ⟪x,y⟫))
  rw [poisson,abs_of_nonneg (mul_nonneg p.le h.1)]
  exact mul_le_of_le_one_right p.le h.2.1

theorem line_integral (μ : Measure E) [IsFiniteMeasure μ] (p : 0 < R) (y : E) :
    line μ R y = ∫ x, poisson R x y ∂μ := by
  have i : Integrable (Function.uncurry (fun t x => cost x (R⁻¹ • (t • y))))
      (CauchyRay.law.prod μ) :=
    Continuum.Cosine.bounded (by apply Continuous.measurable; unfold Function.uncurry cost; fun_prop)
      (fun _ => amount ..)
  rw [line]
  unfold deficit poisson
  rw [integral_integral_swap i,integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have j : Integrable (fun t => cos (t*(R⁻¹ * ⟪x,y⟫))) CauchyRay.law :=
    Continuum.Cosine.bounded (by fun_prop) (fun _ => abs_cos_le_one _)
  simp only [cost,real_inner_smul_right,mul_left_comm R⁻¹,integral_sub (integrable_const _) j,
    CauchyRay.cosine,abs_mul,abs_of_pos (inv_pos.mpr p),integral_const,probReal_univ,one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pointwise (p : 0 < R) (x y : E) :
    |heat R⁻¹ x * |⟪x,y⟫| - poisson R x y| ≤ R * (2*‖y‖^2+1) * (1 - heat R⁻¹ x) := by
  let a := R⁻¹ * |⟪x,y⟫|
  let b := 1 - exp (-a)
  let H := heat R⁻¹ x
  have h : 0 ≤ H := (positive _ _).le
  have t : 0 ≤ 1-H := sub_nonneg.mpr (le_one _ _)
  have j : 0 ≤ a := mul_nonneg (inv_pos.mpr p).le (abs_nonneg _)
  obtain ⟨q,r,_,s⟩ := ExponentialChord.bounds j
  have e : H*a^2 ≤ 2*(1-H)*‖y‖^2 := by
    have u := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (inv_pos.mpr p).le
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j u 2) h
    rw [mul_pow R⁻¹ (‖x‖*‖y‖),mul_pow ‖x‖,← mul_assoc (R⁻¹ ^ 2),← mul_assoc H] at v
    exact v.trans (mul_le_mul_of_nonneg_right (paid ..) (sq_nonneg _))
  have k : |H*a-b| ≤ (2*‖y‖^2+1)*(1-H) := by
    rw [show H*a-b = H*(a-b) - (1-H)*b by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_nonneg h,abs_sub_comm a,abs_of_nonneg (mul_nonneg t q)]
    have z := (mul_le_mul_of_nonneg_left s h).trans e
    nlinarith only [z,mul_le_of_le_one_right t r]
  rw [poisson,show heat R⁻¹ x * |⟪x,y⟫| = R*(H*a) by unfold H a; field_simp,← mul_sub,
    abs_mul,abs_of_pos p,mul_assoc R (2*‖y‖^2+1)]
  exact mul_le_mul_of_nonneg_left k p.le

variable (h : Profile μ K)
include h

theorem comparison (p : 0 < R) (y : E) :
    |moment μ R y - line μ R y| ≤ (2*‖y‖^2+1)*linearCost E K := by
  rw [moment,line_integral μ p,← integral_sub (finite_moment μ p y) (finite_poisson μ p y),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((tail_int μ R⁻¹).const_mul (R*(2*‖y‖^2+1))) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact pointwise p x y
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (control h _ (inv_pos.mpr p).le)
    (by positivity : 0 ≤ R*(2*‖y‖^2+1))).trans_eq ?_
  field_simp

theorem tangent (y : E) :
    ∃ V, (∀ t, 0 < t → |ray μ y t - t*V| ≤ (K*‖y‖^2)*t^2) ∧
      Tendsto (fun R => moment μ R y / (factor*log R)) atTop (𝓝 V) := by
  obtain ⟨V,w,i⟩ := Cusp.read h y
  have z : 0 < factor := by unfold factor; positivity
  have t : Tendsto (fun R => moment μ R y / log R) atTop (𝓝 (factor*V)) := by
    refine i.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ ((tendsto_const_nhds (x := (2*‖y‖^2+1)*linearCost E K)).div_atTop tendsto_log_atTop))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R p
    rw [dist_comm,Real.dist_eq,← sub_div,abs_div,abs_of_pos (log_pos p)]
    exact div_le_div_of_nonneg_right (comparison h (zero_lt_one.trans p) y) (log_pos p).le
  refine ⟨V,w,?_⟩
  simpa only [div_div_eq_mul_div,div_div,mul_comm (log _),mul_div_cancel_left₀ _ z.ne'] using
    t.div_const factor

end Continuum.SpectralMoment
