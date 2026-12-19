module

public import Lattice.LevelColdIncrement
public import Lattice.TubeExpansion

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped Classical RealInnerProductSpace Lattice.Symbol Lattice.Angular
open Continuum.Directions Continuum.ThresholdBand Continuum.ThresholdSpectrum
open Continuum.LogisticLaw
namespace Lattice.LevelCold

variable {d : Type*} [Fintype d] {X : Type*} [MeasurableSpace X]
  (σ : Measure X) [IsFiniteMeasure σ]
  (S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d))

def normalMap (x : X) : Sphere (EuclideanSpace ℝ d) :=
  ⟨S.normal x, by simpa [Metric.mem_sphere,dist_zero_right] using S.unit x⟩

theorem normalMap_measurable : Measurable (normalMap S) :=
  S.meas.subtype_mk

def normals : Measure (Sphere (EuclideanSpace ℝ d)) :=
  σ.map (normalMap S)

instance normals_finite : IsFiniteMeasure (normals σ S) :=
  Measure.isFiniteMeasure_map _ _

omit [IsFiniteMeasure σ] in
theorem width_normals (y : EuclideanSpace ℝ d) :
    width (normals σ S) y = ∫ x, |⟪S.normal x,y⟫| ∂σ := by
  unfold width normals
  rw [integral_map (normalMap_measurable S).aemeasurable (by fun_prop)]
  rfl

theorem normal_projection (x : X) (y : EuclideanSpace ℝ d) :
    |⟪S.normal x,y⟫| ≤ ‖y‖ := by
  simpa [S.unit x] using abs_real_inner_le_norm (S.normal x) y

def normalTerm (y : EuclideanSpace ℝ d) (T : ℝ) (p : X × (ℝ × ℝ)) : ℝ :=
  overlap ⟪S.normal p.1,y⟫ ((T/S.speed p.1)*(p.2.1-p.2.2))

theorem normalTerm_measurable (y : EuclideanSpace ℝ d) (T : ℝ) : Measurable (normalTerm S y T) := by
  have hm : Measurable (fun p : X × (ℝ × ℝ) => ⟪S.normal p.1,y⟫) :=
    ((continuous_id.inner continuous_const).measurable.comp S.meas).comp measurable_fst
  have hv := S.valid.comp (measurable_fst : Measurable (Prod.fst : X × (ℝ × ℝ) → X))
  unfold normalTerm overlap
  fun_prop

theorem normalTerm_bound (y : EuclideanSpace ℝ d) (T : ℝ) (p : X × (ℝ × ℝ)) :
    ‖normalTerm S y T p‖ ≤ ‖y‖ := by
  unfold normalTerm overlap
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ (abs_nonneg _)).trans (normal_projection S p.1 y)) (norm_nonneg _)

theorem normalTerm_integrable (y : EuclideanSpace ℝ d) (T : ℝ) :
    Integrable (normalTerm S y T) (σ.prod (law.prod law)) :=
  (integrable_const ‖y‖).mono' (normalTerm_measurable S y T).aestronglyMeasurable
    (ae_of_all _ (normalTerm_bound S y T))

theorem mean_normal (y : EuclideanSpace ℝ d) (T : ℝ) :
    (∫ x, normal law T S y x ∂σ) =
      ∫ p, normalTerm S y T p ∂σ.prod (law.prod law) := by
  rw [integral_prod _ (normalTerm_integrable σ S y T)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    rw [normal,Continuum.ThresholdSpectrum.gap]
    rfl

theorem mean_normal_zero (y : EuclideanSpace ℝ d) :
    (∫ p, normalTerm S y 0 p ∂σ.prod (law.prod law)) = width (normals σ S) y := by
  rw [integral_prod _ (normalTerm_integrable σ S y 0),width_normals]
  simp [normalTerm,overlap]

theorem cooling_normal (y : EuclideanSpace ℝ d) :
    Tendsto (fun T : ℝ => ∫ x, normal law T S y x ∂σ) (𝓝[>] 0)
      (𝓝 (width (normals σ S) y)) := by
  simp_rw [mean_normal σ S y]
  rw [← mean_normal_zero σ S y]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖y‖)
    (Eventually.of_forall fun T => (normalTerm_measurable S y T).aestronglyMeasurable)
    (Eventually.of_forall fun T => ae_of_all _ (normalTerm_bound S y T))
    (integrable_const _) ?_
  refine ae_of_all _ fun p => ?_
  have h : Continuous (fun T => normalTerm S y T p) := by
    unfold normalTerm overlap
    fun_prop
  exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Lattice.LevelCold
