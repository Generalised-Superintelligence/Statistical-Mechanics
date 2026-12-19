module

public import Lattice.WarmBoundaryDef
public import Lattice.WarmUAlgebra
public import Lattice.WarmBilinearIntegral
public import Lattice.WarmJensen

@[expose] public section
noncomputable section

open MeasureTheory Set UnitAddTorus Real
open scoped Classical Lattice.Symbol Lattice.Angular
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
open Lattice.Atoms
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d]
variable {a : UnitAddTorus d → ℝ} {f : ℝ → ℝ} {u v ε : ℝ}

omit [Fintype d] in
theorem continuous_rotate :
    Continuous (Angular.rotate : EuclideanSpace ℝ d → UnitAddTorus d) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    ((continuous_apply i).comp
      ((continuous_const : Continuous (fun _ : EuclideanSpace ℝ d => ((2*π)⁻¹ : ℝ))).smul
        (PiLp.continuous_ofLp 2 (fun _ : d => ℝ))))

theorem measurable_density (ha : Continuous a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v) :
    Measurable (fun q : Sphere (EuclideanSpace ℝ d) × ℝ => density a f q.1 q.2) := by
  let T := UnitAddTorus d
  let Y := Sphere (EuclideanSpace ℝ d)
  have hs : Continuous (fun q : (Y × ℝ) × T =>
      q.2 + Angular.rotate (q.1.2 • (q.1.1 : EuclideanSpace ℝ d))) := by
    apply continuous_snd.add
    apply continuous_rotate.comp
    fun_prop
  have h := WarmU.measurable_pair huv hf (ha.measurable.comp measurable_snd)
    (ha.measurable.comp hs.measurable) (fun _ => hr _) (fun _ => hr _)
  have h' := h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure T))
  exact h'.measurable.div (by fun_prop)

theorem measurable_directional (ha : Continuous a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v) :
    Measurable (directional a f) :=
  (measurable_density ha huv hf hr).stronglyMeasurable.integral_prod_right'.measurable

theorem U_variance (b c : ℝ) : WarmU.U LayerTransfer.variance b c = (b-c)^2 := by
  unfold WarmU.U
  calc
    _ = ∫ t in (0:ℝ)..1, (b-c)^2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      have ht₀ : t ≠ 0 := ht.1.ne'
      have ht₁ : 1-t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      unfold WarmU.integrand WarmU.blend LayerTransfer.variance
      field_simp
      ring
    _ = _ := by simp

theorem variance_density (a : UnitAddTorus d → ℝ) (y : Sphere (EuclideanSpace ℝ d))
    (t : ℝ) :
    density a LayerTransfer.variance y t = WarmBilinear.density a a (y : EuclideanSpace ℝ d) t := by
  unfold density WarmBilinear.density
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp; rw [U_variance, pow_two]

theorem variance_density_nonneg (a : UnitAddTorus d → ℝ) (y : Sphere (EuclideanSpace ℝ d))
    (t : ℝ) : 0 ≤ density a LayerTransfer.variance y t := by
  unfold density
  apply div_nonneg
  · exact integral_nonneg fun x => by rw [U_variance]; positivity
  · positivity

theorem variance_density_integrable (ha : Continuous a) (hM : FirstMoment a)
    (y : Sphere (EuclideanSpace ℝ d)) : Integrable (density a LayerTransfer.variance y) := by
  rw [show density a LayerTransfer.variance y = WarmBilinear.density a a (y : EuclideanSpace ℝ d)
    from funext (variance_density a y)]
  exact WarmBilinear.integrable ha ha (first_squared hM) (first_squared hM) _

theorem variance_directional (ha : Continuous a) (hM : FirstMoment a) :
    directional a LayerTransfer.variance =
      normalSeries (fun k => Symbol.coeff a k * Symbol.coeff a (-k)) := by
  funext y
  unfold directional
  simp_rw [variance_density]
  exact WarmBilinear.formula ha ha (first_squared hM) (first_squared hM) _

theorem variance_directional_integrable (ha : Continuous a) (hM : FirstMoment a)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] :
    Integrable (directional a LayerTransfer.variance) σ := by
  rw [variance_directional ha hM]
  exact normalSeries_integrable (mixed_moment hM hM)

theorem variance_directional_nonneg (a : UnitAddTorus d → ℝ) (y : Sphere (EuclideanSpace ℝ d)) :
    0 ≤ directional a LayerTransfer.variance y :=
  integral_nonneg (variance_density_nonneg a y)

theorem square_increment_integrable (ha : Continuous a) (z : UnitAddTorus d) :
    Integrable (fun x => (a x-a (x+z))^2) := by
  exact ((ha.sub (ha.comp (continuous_id.add continuous_const))).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem U_pair_integrable (ha : Continuous a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) (ht : WarmU.TaylorBound f u v ε) (z : UnitAddTorus d) :
    Integrable (fun x => WarmU.U f (a x) (a (x+z))) := by
  have hs : Continuous (fun x : UnitAddTorus d => a (x+z)) :=
    ha.comp (continuous_id.add continuous_const)
  have hm := WarmU.measurable_pair huv hf ha.measurable hs.measurable hr (fun x => hr (x+z))
  apply ((square_increment_integrable ha z).const_mul ε).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact WarmU.bound hε ht (hr _) (hr _)

theorem density_bound_of_taylor (ha : Continuous a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) (ht : WarmU.TaylorBound f u v ε)
    (y : Sphere (EuclideanSpace ℝ d)) (t : ℝ) :
    |density a f y t| ≤ ε * density a LayerTransfer.variance y t := by
  let z := Angular.rotate (t • (y : EuclideanSpace ℝ d))
  have hU := U_pair_integrable ha huv hf hr hε ht z
  unfold density
  simp_rw [U_variance]
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 4*π*t^2), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∫ x, |WarmU.U f (a x) (a (x+z))| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => WarmU.U f (a x) (a (x+z)))
    _ ≤ ∫ x, ε * (a x-a (x+z))^2 :=
      integral_mono hU.abs ((square_increment_integrable ha z).const_mul ε)
        (fun x => WarmU.bound hε ht (hr _) (hr _))
    _ = _ := integral_const_mul _ _

end Lattice.WarmBoundary
