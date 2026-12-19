module

public import Continuum.WarmComparison

/-!
# The first moment and a uniform bound after subtracting it

At positive temperature the first moment can be large. The constant
in the comparison of the two remainders does not involve either
first moment.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison
namespace Continuum.MomentLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {K M L R : ℝ} {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

def moment (μ : Measure E) (τ : Measure (Sphere E)) := ∫ x, width τ x ∂μ

def error (ν : Measure E) (τ : Measure (Sphere E)) (L : ℝ) (x : E) :=
  L * deficit ν (L⁻¹ • x) - width τ x

variable (n : Models ν τ M)
include n

omit [FiniteDimensional ℝ E] [IsFiniteMeasure ν] [BorelSpace E] [IsFiniteMeasure τ] in
theorem bound (l : 0 < L) (x : E) :
    |error ν τ L x| ≤ (M/L) * ‖x‖^2 := by
  have v := n.residue (L⁻¹ • x)
  rw [scale τ _ (inv_pos.mpr l).le,norm_smul_of_nonneg (inv_pos.mpr l).le] at v
  have u := mul_le_mul_of_nonneg_left v l.le
  rw [← abs_of_pos l,← abs_mul] at u
  rw [abs_of_pos l,mul_sub,mul_inv_cancel_left₀ l.ne'] at u
  exact u.trans_eq (by field_simp)

omit [FiniteDimensional ℝ E] [IsFiniteMeasure ν] [BorelSpace E] [IsFiniteMeasure τ] in
theorem profile : Profile ν (2*M) := by
  have h := n.nonneg
  refine ⟨by positivity,fun x y => (n.shift x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),fun a p x => ?_⟩
  have l := (bound n (zero_lt_one.trans_le p) x).trans
    (mul_le_mul_of_nonneg_right (div_le_self h p) (sq_nonneg _))
  have v := abs_sub_le (a * deficit ν (a⁻¹ • x)) (width τ x) (deficit ν x)
  rw [abs_sub_comm (width τ x)] at v
  exact v.trans ((add_le_add l (n.residue x)).trans_eq (by ring))

omit [FiniteDimensional ℝ E] [IsFiniteMeasure ν] [BorelSpace E] [IsFiniteMeasure τ] in
theorem zoom (x : E) :
    Tendsto (fun R : ℝ => R * deficit ν (R⁻¹ • x)) atTop (𝓝 (width τ x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := M * ‖x‖^2)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R p
  rw [Real.norm_eq_abs]
  exact (bound n p x).trans_eq (by simp only [id_eq]; ring)

omit [FiniteDimensional ℝ E] [IsFiniteMeasure ν] [BorelSpace E] [IsFiniteMeasure τ] in
theorem linear (l : 0 < L) (x : E) :
    |L * deficit ν (L⁻¹ • x)| ≤ M * ‖x‖ := by
  have r := n.shift 0 (L⁻¹ • x)
  rw [zero_add,Cosine.zero,sub_zero,norm_smul_of_nonneg (inv_pos.mpr l).le] at r
  rw [abs_mul,abs_of_pos l]
  exact (mul_le_mul_of_nonneg_left r l.le).trans_eq (by field_simp)

omit [FiniteDimensional ℝ E] [IsFiniteMeasure τ] in
theorem limit (i : Integrable (fun x : E => ‖x‖) μ) :
    Tendsto (value μ ν) atTop (𝓝 (moment μ τ)) := by
  let F := fun (R : ℝ) (x : E) => R * deficit ν (R⁻¹ • x)
  have j : Tendsto (fun R => ∫ x, F R x ∂μ) atTop (𝓝 (moment μ τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M*‖x‖)
      (Eventually.of_forall fun R => ((Cosine.integral μ ν R⁻¹).const_mul R).aestronglyMeasurable)
      ?_ (i.const_mul M) (ae_of_all _ (zoom n))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R p
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact linear n p x
  simp only [F,integral_const_mul] at j
  exact j

omit [IsFiniteMeasure τ] in
theorem transfer (a : Envelope μ K) (b : Envelope ρ K) (h : difference μ ρ K)
    (i : Integrable (fun x : E => ‖x‖) μ) (j : Integrable (fun x : E => ‖x‖) ρ)
    (l : 0 < L) :
    |value μ ν L - moment μ τ - (value ρ ν L - moment ρ τ)| ≤
      constant E K (2*M) / L^(1/3:ℝ) := by
  rw [show value μ ν L - moment μ τ - (value ρ ν L - moment ρ τ) =
    value μ ν L - value ρ ν L - (moment μ τ - moment ρ τ) by ring]
  have w := ((limit n i).sub (limit n j)).comp (tendsto_id.const_mul_atTop l)
  apply le_of_tendsto ((tendsto_const_nhds.sub w).abs)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r p
  exact WarmComparison.compare a b h (profile n) p l

end Continuum.MomentLimit
