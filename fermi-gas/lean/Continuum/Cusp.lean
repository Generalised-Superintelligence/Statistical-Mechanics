module

public import Continuum.PairedExpansion

/-!
# The directional derivative recovered from a Cauchy line

The cancellation estimate for rescalings implies the existence of
the tangent deficit. Pairing against a Cauchy line reads this tangent
as a logarithmic growth rate.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.CauchyPair
namespace Continuum.Cusp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K M L : ℝ}

def zoom (μ : Measure E) (x : E) (R : ℝ) := R*deficit μ (R⁻¹ • x)

variable (h : Profile μ K)
include h

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
theorem zoom_error (x : E) {t R : ℝ} (p : 0 < t) (q : 1 ≤ t*R) :
    |t*zoom μ x R - ray μ x t| ≤ (K*‖x‖^2)*t^2 := by
  have j := h.cancel _ q (t • x)
  rw [smul_smul,mul_inv,show t⁻¹*R⁻¹*t = R⁻¹ by field_simp,
    norm_smul_of_nonneg p.le,mul_pow] at j
  rw [zoom,ray,← mul_assoc]
  exact j.trans_eq (by ring)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
theorem zoom_limit (x : E) :
    ∃ V, Tendsto (zoom μ x) atTop (𝓝 V) ∧
      ∀ t, 0 < t → |ray μ x t - t*V| ≤ (K*‖x‖^2)*t^2 := by
  have c : CauchySeq (zoom μ x) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε p
    obtain ⟨R,u⟩ := exists_gt (max 0 (K*‖x‖^2/ε))
    obtain ⟨r,j⟩ := max_lt_iff.mp u
    refine ⟨R,fun y q => ?_⟩
    have w := zoom_error h x (inv_pos.mpr r) ((inv_mul_cancel₀ r.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left q (inv_pos.mpr r).le))
    rw [ray,show deficit μ (R⁻¹ • x) = R⁻¹*zoom μ x R by rw [zoom,inv_mul_cancel_left₀ r.ne'],
      ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr r),inv_mul_le_iff₀ r,
      show R*(K*‖x‖^2*R⁻¹^2) = (K*‖x‖^2)/R by field_simp] at w
    rw [Real.dist_eq]
    exact w.trans_lt ((div_lt_iff₀ r).mpr (by rw [mul_comm ε]; exact (div_lt_iff₀ p).mp j))
  obtain ⟨V,v⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨V,v,fun t p => ?_⟩
  rw [abs_sub_comm]
  apply le_of_tendsto (((v.const_mul t).sub_const _).abs)
  filter_upwards [(tendsto_id.const_mul_atTop p).eventually_ge_atTop 1] with R q
  exact zoom_error h x p q

omit [FiniteDimensional ℝ E] in
theorem read (x : E) :
    ∃ V, (∀ t, 0 < t → |ray μ x t - t*V| ≤ (K*‖x‖^2)*t^2) ∧
      Tendsto (fun R => line μ R x / log R) atTop (𝓝 (factor*V)) := by
  obtain ⟨V,_,w⟩ := zoom_limit h x
  refine ⟨V,w,?_⟩
  have m : Measurable (ray μ x) :=
    ((Continuum.Cosine.limit μ).comp (continuous_id.smul (continuous_const (y := x)))).measurable
  let B := finitePart (ray μ x) V
  let M := (π/2+1)*(K*‖x‖^2)
  have n := h.nonneg
  have d : 0 ≤ M := by unfold M; positivity
  have z : 0 < factor := by unfold factor; positivity
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := factor*(M+|B|))).div_atTop tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R p
  have t := (SoftCutoff.expansion m (fun _ _ => cap μ _) w p.le).trans (div_le_self d p.le)
  have l := log_pos p
  rw [direction μ R x (zero_lt_one.trans p),Real.norm_eq_abs,div_sub' l.ne',
    abs_div,abs_of_pos l,mul_comm (log R),mul_assoc factor V,← mul_sub,abs_mul,abs_of_pos z]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ z.le) l.le
  have e := abs_sub_le (SoftCutoff.average (ray μ x) R) (V*log R+B) (V*log R)
  rw [add_sub_cancel_left] at e
  exact e.trans (add_le_add_left t _)

end Continuum.Cusp
