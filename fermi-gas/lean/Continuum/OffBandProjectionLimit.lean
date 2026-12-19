module

public import Continuum.OffBandProjectionFourier

/-!
# The full-line limit of the truncated packets
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.Band (Window Dom kernel)
open Continuum.IntervalShells (segment)
open Continuum.RoundWindow (reference)
open Continuum.PhaseModulation (value)
open Continuum.IntervalExterior (expanding)
open Continuum.IntervalHalf (halfFor half)
namespace Continuum.OffBandProjection

theorem lifted_norm (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) :
    ‖lifted Γ s f‖^2 = ∫ x in (segment 0 s).region, ‖value f x‖^2 := by
  have h := congrArg (RCLike.re (K := ℂ)) (nested_pair Γ (le_refl s) f)
  simpa only [inner_self_eq_norm_sq,RCLike.re_eq_complex_re,Complex.ofReal_re] using h

theorem lifted_increment (Γ : Window ℝ) (f : Dom Γ) {s t : ℝ}
    (hs : 0 ≤ s) (st : s ≤ t) :
    ‖lifted Γ t f - lifted Γ s f‖^2 = ∫ x in (segment s t).region, ‖value f x‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),nested_pair Γ st,lifted_norm,lifted_norm]
  rw [RCLike.re_eq_complex_re,Complex.ofReal_re]
  have h := IntervalExterior.whole_integrable Γ f
  have q := setIntegral_union (IntervalHalf.disjoint 0 s t) (segment s t).measurable
    (f := fun x => ‖value f x‖^2) h.integrableOn h.integrableOn
  have u := congrArg Band.Window.region (IntervalHalf.join hs st)
  change (segment 0 s).region ∪ (segment s t).region = (segment 0 t).region at u
  rw [u] at q
  linarith

theorem increment_tail (Γ : Window ℝ) (f : Dom Γ) {N s t : ℝ}
    (positive : 0 ≤ N) (sufficient : N ≤ s) (ordered : s ≤ t) :
    ‖lifted Γ t f - lifted Γ s f‖^2 ≤ ‖f‖^2 -
      ∫ x in (expanding 0 N).region, ‖value f x‖^2 := by
  rw [lifted_increment Γ f (positive.trans sufficient) ordered]
  have integrable := IntervalExterior.whole_integrable Γ f
  have contained : (segment s t).region ⊆ (expanding 0 N).regionᶜ := by
    intro x hx
    change x ∈ Ico s t at hx
    change x ∉ Ico (-N) (2*0+N)
    intro h
    linarith only [sufficient,hx.1,h.2]
  have mono := setIntegral_mono_set (μ := volume)
    (f := fun x : ℝ => ‖value f x‖^2) (s := (segment s t).region)
    (t := (expanding 0 N).regionᶜ)
    integrable.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ h => contained h)
  rw [setIntegral_compl (expanding 0 N).measurable integrable,
    IntervalExterior.whole_energy Γ f] at mono
  exact mono

theorem exists_lifted_limit (Γ : Window ℝ) (f : Dom Γ) :
    ∃ w : Full, Tendsto (fun s : ℝ => lifted Γ s f) atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hp
  have limit := (tendsto_const_nhds (x := ‖f‖^2)).sub
    (IntervalExterior.integral_limit Γ 0 f)
  rw [sub_self] at limit
  obtain ⟨N,positive,small⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (limit.eventually (gt_mem_nhds (pow_pos hp 2)))).exists
  refine ⟨N,?_⟩
  intro s hs t ht
  have forward {m n : ℝ} (hm : N ≤ m) (mn : m ≤ n) :
      dist (lifted Γ n f) (lifted Γ m f) < ε := by
    rw [dist_eq_norm]
    have h := (increment_tail Γ f positive hm mn).trans_lt small
    by_contra! z
    exact (not_lt_of_ge (pow_le_pow_left₀ hp.le z 2)) h
  rcases le_total s t with e|e
  · rw [dist_comm]
    exact forward hs e
  · exact forward ht e

def fullHalf (Γ : Window ℝ) (f : Dom Γ) : Full :=
  (exists_lifted_limit Γ f).choose

theorem lifted_limit (Γ : Window ℝ) (f : Dom Γ) :
    Tendsto (fun s : ℝ => lifted Γ s f) atTop (𝓝 (fullHalf Γ f)) :=
  (exists_lifted_limit Γ f).choose_spec

theorem full_band (Γ : Window ℝ) (f : Dom Γ) :
    ZeroExtension.restrict volume Γ.region (fullHalf Γ f) = halfFor Γ f := by
  have h := ((ZeroExtension.restrict volume Γ.region).continuous.tendsto _).comp (lifted_limit Γ f)
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall fun s => lifted_band Γ s f))
    (IntervalHalf.strongFor Γ f)

theorem full_pair (Γ : Window ℝ) (f g : Dom Γ) :
    ⟪fullHalf Γ f,fullHalf Γ g⟫_ℂ = ⟪f,halfFor Γ g⟫_ℂ := by
  have h := (lifted_limit Γ f).inner (𝕜 := ℂ) (lifted_limit Γ g)
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall fun s => same_time_pair Γ s f g))
    (tendsto_const_nhds.inner (IntervalHalf.strongFor Γ g))

theorem half_symmetric (Γ : Window ℝ) (f g : Dom Γ) :
    ⟪halfFor Γ f,g⟫_ℂ = ⟪f,halfFor Γ g⟫_ℂ := by
  rw [← inner_conj_symm (halfFor Γ f) g,← full_pair Γ g f,inner_conj_symm,full_pair]

theorem inner_split {s : Set ℝ} (m : MeasurableSet s) (u v : Full) :
    ⟪u,v⟫_ℂ =
      ⟪ZeroExtension.restrict volume s u,ZeroExtension.restrict volume s v⟫_ℂ +
      ⟪ZeroExtension.restrict volume sᶜ u,ZeroExtension.restrict volume sᶜ v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def]
  have e (A : Set ℝ) :
      (∫ x in A, ⟪ZeroExtension.restrict volume A u x,ZeroExtension.restrict volume A v x⟫_ℂ) =
        ∫ x in A, ⟪u x,v x⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [ZeroExtension.action A u,ZeroExtension.action A v] with x a b
    rw [a,b]
  rw [e,e,integral_add_compl m (L2.integrable_inner _ _)]

/-- The complementary restriction of the full-line limit carries exactly
the defect of the finite-band half-line compression. -/
theorem full_defect (Γ : Window ℝ) (f g : Dom Γ) :
    ⟪f,(halfFor Γ - halfFor Γ * halfFor Γ) g⟫_ℂ =
      ⟪ZeroExtension.restrict volume Γ.regionᶜ (fullHalf Γ f),
        ZeroExtension.restrict volume Γ.regionᶜ (fullHalf Γ g)⟫_ℂ := by
  have h := inner_split Γ.measurable (fullHalf Γ f) (fullHalf Γ g)
  rw [full_pair,full_band,full_band,half_symmetric] at h
  change ⟪f,halfFor Γ g - halfFor Γ (halfFor Γ g)⟫_ℂ = _
  rw [inner_sub_right,h,add_sub_cancel_left]

end Continuum.OffBandProjection
