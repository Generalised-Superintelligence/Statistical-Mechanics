module

public import Continuum.IntervalExterior

/-!
# Compression to a half-line

The operators for intervals from zero to a growing endpoint form a
strongly Cauchy family on a bounded frequency window. The energy of
the Fourier transform outside a large symmetric interval controls
every increment. The opposite half-line has the complementary limit.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.Band (Window Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalShells (segment)
open Continuum.PhaseModulation (value)
open Continuum.IntervalExterior (expanding)
namespace Continuum.IntervalHalf

theorem join {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    Band.union (segment a b) (segment b c) = segment a c := by
  apply IntervalTransport.ext
  ext x
  change x ∈ Ico a b ∪ Ico b c ↔ x ∈ Ico a c
  simp only [mem_union,mem_Ico]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact ⟨h₁,h₂.trans_le bc⟩
    · exact ⟨ab.trans h₁,h₂⟩
  · intro h
    by_cases hb : x < b
    · exact Or.inl ⟨h.1,hb⟩
    · exact Or.inr ⟨le_of_not_gt hb,h.2⟩

theorem disjoint (a b c : ℝ) : Disjoint (segment a b).region (segment b c).region := by
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  change x ∈ Ico a b at h₁
  change x ∈ Ico b c at h₂
  exact (not_lt_of_ge h₂.1) h₁.2

theorem increment (Γ : Window ℝ) {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    kernel Γ (segment a c) - kernel Γ (segment a b) = kernel Γ (segment b c) := by
  have h := SignedDuality.union (segment a b) (segment b c) Γ (disjoint a b c)
  rw [join ab bc] at h
  rw [h,add_sub_cancel_left]

theorem tail_bound (Γ : Window ℝ) (f : Dom Γ) {N s t : ℝ}
    (positive : 0 ≤ N) (sufficient : N ≤ s) (ordered : s ≤ t) :
    ‖kernel Γ (segment 0 t) f - kernel Γ (segment 0 s) f‖^2 ≤
      ‖f‖^2 - ∫ x in (expanding 0 N).region, ‖value f x‖^2 := by
  rw [← sub_apply,increment Γ (positive.trans sufficient) ordered]
  refine (BandEnergy.cost Γ (segment s t) f).trans ?_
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

theorem exists_limit (Γ : Window ℝ) (f : Dom Γ) :
    ∃ w : Dom Γ, Tendsto (fun s : ℝ => kernel Γ (segment 0 s) f) atTop (𝓝 w) := by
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
      dist (kernel Γ (segment 0 n) f) (kernel Γ (segment 0 m) f) < ε := by
    rw [dist_eq_norm]
    have h := (tail_bound Γ f positive hm mn).trans_lt small
    by_contra! z
    exact (not_lt_of_ge (pow_le_pow_left₀ hp.le z 2)) h
  rcases le_total s t with e|e
  · rw [dist_comm]
    exact forward hs e
  · exact forward ht e

def limitVector (Γ : Window ℝ) (f : Dom Γ) : Dom Γ :=
  (exists_limit Γ f).choose

theorem point_limit (Γ : Window ℝ) (f : Dom Γ) :
    Tendsto (fun s : ℝ => kernel Γ (segment 0 s) f) atTop (𝓝 (limitVector Γ f)) :=
  (exists_limit Γ f).choose_spec

theorem contract (Γ : Window ℝ) (f : Dom Γ) :
    ‖limitVector Γ f‖ ≤ ‖f‖ :=
  le_of_tendsto ((point_limit Γ f).norm)
    (Eventually.of_forall fun s => BandEnergy.contract Γ (segment 0 s) f)

def linear (Γ : Window ℝ) : Dom Γ →ₗ[ℂ] Dom Γ where
  toFun := limitVector Γ
  map_add' x y := by
    refine tendsto_nhds_unique (point_limit Γ (x+y)) ?_
    exact ((point_limit Γ x).add (point_limit Γ y)).congr'
      (Eventually.of_forall fun s => (map_add (kernel Γ (segment 0 s)) x y).symm)
  map_smul' c x := by
    refine tendsto_nhds_unique (point_limit Γ (c • x)) ?_
    exact ((point_limit Γ x).const_smul c).congr'
      (Eventually.of_forall fun s => (map_smul (kernel Γ (segment 0 s)) c x).symm)

/-- The half-line compression on a fixed bounded frequency window. -/
def halfFor (Γ : Window ℝ) : Dom Γ →L[ℂ] Dom Γ :=
  (linear Γ).mkContinuous 1 (fun f => by
    change ‖limitVector Γ f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact contract Γ f)

theorem strongFor (Γ : Window ℝ) (f : Dom Γ) :
    Tendsto (fun s : ℝ => kernel Γ (segment 0 s) f) atTop (𝓝 (halfFor Γ f)) :=
  point_limit Γ f

theorem effectFor (Γ : Window ℝ) : PencilBound.Effect (halfFor Γ) := by
  intro f
  have v := ((innerSL ℂ f).continuous.tendsto _).comp (strongFor Γ f)
  have q := (Complex.continuous_re.tendsto _).comp v
  change Tendsto (fun s : ℝ => GramSeries.quad (kernel Γ (segment 0 s)) f)
    atTop (𝓝 (GramSeries.quad (halfFor Γ) f)) at q
  exact isClosed_Icc.mem_of_tendsto q
    (Eventually.of_forall fun s => SignedDuality.effect (segment 0 s) Γ f)

theorem reflectedFor (Γ : Window ℝ) (f : Dom Γ) :
    Tendsto (fun s : ℝ => kernel Γ (segment (-s) 0) f) atTop (𝓝 ((1 - halfFor Γ) f)) := by
  have a := (IntervalExterior.strong_limit Γ 0 f).sub (strongFor Γ f)
  change Tendsto _ atTop (𝓝 (f - halfFor Γ f))
  refine a.congr' ((eventually_ge_atTop (0:ℝ)).mono ?_)
  intro s hs
  have u := SignedDuality.union (segment (-s) 0) (segment 0 s) Γ (disjoint (-s) 0 s)
  rw [join (neg_nonpos.mpr hs) hs] at u
  change kernel Γ (segment (-s) (2*0+s)) f - kernel Γ (segment 0 s) f = _
  rw [mul_zero,zero_add,u,add_apply,add_sub_cancel_right]

def half : Dom (reference ℝ) →L[ℂ] Dom (reference ℝ) := halfFor (reference ℝ)

theorem strong (f : Dom (reference ℝ)) :
    Tendsto (fun s : ℝ => kernel (reference ℝ) (segment 0 s) f) atTop (𝓝 (half f)) :=
  strongFor (reference ℝ) f

theorem effect : PencilBound.Effect half := effectFor (reference ℝ)

theorem reflected (f : Dom (reference ℝ)) :
    Tendsto (fun s : ℝ => kernel (reference ℝ) (segment (-s) 0) f) atTop (𝓝 ((1-half) f)) :=
  reflectedFor (reference ℝ) f

end Continuum.IntervalHalf
