module

public import Continuum.SpectralMoment
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Positive angular measures at finite scales

The atom at frequency zero carries zero first moment. Its choice
of direction can be made arbitrarily.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.CauchyPair Continuum.HeatTransfer
open Continuum.SpectralMoment
namespace Continuum.AngularMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [IsFiniteMeasure μ] {K R : ℝ}
variable [Nontrivial E]

open scoped Classical in
def angle (x : E) : Sphere E :=
  let a : Sphere E := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype.some
  ⟨if x = 0 then (a:E) else NormedSpace.normalize x, by
    split
    · exact a.2
    · simp [NormedSpace.norm_normalize_eq_one_iff, *]⟩

omit [FiniteDimensional ℝ E] in
theorem measurable_angle : Measurable (angle (E := E)) := by
  unfold angle
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem recover (x : E) : ‖x‖ • (angle x : E) = x := by
  by_cases hx : x = 0 <;> simp [hx,angle]

def distribution (μ : Measure E) [IsFiniteMeasure μ] (R : ℝ) : FiniteMeasure (Sphere E) :=
  if p : 1 < R then
    let ρ := μ.withDensity fun x => ENNReal.ofReal (weight R x)
    letI : IsFiniteMeasure ρ := by
      apply isFiniteMeasure_withDensity_ofReal
      suffices t : Integrable (weight R) μ from t.2
      refine Continuum.Cosine.bounded (by unfold weight heat; fun_prop) (K := R) fun x => ?_
      obtain ⟨a,b⟩ := weight_range (zero_lt_one.trans p) x
      rwa [abs_of_nonneg a]
    ⟨(factor*log R)⁻¹.toNNReal • ρ.map angle, inferInstance⟩
  else 0

theorem identity (μ : Measure E) [IsFiniteMeasure μ] (p : 1 < R) (y : E) :
    width (distribution μ R) y = SpectralMoment.moment μ R y / (factor*log R) := by
  have q := zero_lt_one.trans p
  have k := log_pos p
  have z : 0 < factor := by unfold factor; positivity
  simp only [distribution,p,↓reduceDIte,width]
  change (∫ u : Sphere E, |⟪(u:E),y⟫| ∂ENNReal.ofReal (factor*log R)⁻¹ •
    (μ.withDensity (fun x => ENNReal.ofReal (weight R x))).map angle) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map measurable_angle.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by unfold weight heat; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),div_eq_inv_mul,SpectralMoment.moment]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (weight_range q x).1,smul_eq_mul,weight,mul_assoc]
  have j : ⟪‖x‖ • (angle x : E),y⟫ = ⟪x,y⟫ := by rw [recover]
  rw [← j,real_inner_smul_left,abs_mul,abs_norm]

theorem limit (h : Profile μ K) (y : E) :
    ∃ V, (∀ t, 0 < t → |ray μ y t - t*V| ≤ (K*‖y‖^2)*t^2) ∧
      Tendsto (fun R => width (distribution μ R) y) atTop (𝓝 V) := by
  obtain ⟨V,w,i⟩ := tangent h y
  exact ⟨V,w,i.congr' (Eventually.mono (eventually_gt_atTop 1) fun _ p => (identity μ p y).symm)⟩

end Continuum.AngularMeasure
