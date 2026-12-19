module

public import Continuum.SurfaceModel

/-!
# A quantitative two-scale limit from uniform local approximations
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
open Continuum.TangentBound (rate)
namespace Continuum.TwoScaleLimit

variable {f g h : ℝ → ℝ} {r s η K q C L : ℝ} {d : ℕ}

def Approx (f g : ℝ → ℝ) (d : ℕ) (η K q C : ℝ) :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r : ℝ, 1 ≤ r →
    |f (r/t) - g r| ≤ K*r^(-η) + C*rate d r t q

theorem right (u : 0 < r) : Tendsto (fun L : ℝ => r/L) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L l using div_pos u l

theorem error (p : 0 < q) (r K η C : ℝ) (d : ℕ) :
    Tendsto (fun L : ℝ => K*r^(-η) + C*rate d r (r/L) q) atTop (𝓝 (K*r^(-η))) := by
  have e : Tendsto (fun L : ℝ => r/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have u := ((e.rpow_const (p:=q) (Or.inr p.le)).mul_const ((r^d)^2)).const_mul C
  simpa [rate,Real.zero_rpow p.ne'] using u.const_add (K*r^(-η))

theorem comparison (p : 0 < q) (h : Approx f g d η K q C)
    (i : 1 ≤ r) (j : 1 ≤ s) :
    |g r - g s| ≤ K*r^(-η) + K*s^(-η) := by
  have u := zero_lt_one.trans_le i
  have v := zero_lt_one.trans_le j
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((error p r K η C d).add (error p s K η C d))
  filter_upwards [(right u).eventually h,(right v).eventually h,
    eventually_gt_atTop (0:ℝ)] with L b c l
  have a := b r i
  have z := c s j
  rw [show r/(r/L) = L by field_simp,abs_sub_comm] at a
  rw [show s/(s/L) = L by field_simp] at z
  exact (abs_sub_le _ (f L) _).trans (add_le_add a z)

theorem converge (e : Tendsto h atTop (𝓝 0))
    (a : ∀ {r s : ℝ}, 1 ≤ r → 1 ≤ s → |g r - g s| ≤ h r + h s) :
    ∃ c : ℝ, Tendsto g atTop (𝓝 c) ∧ ∀ r : ℝ, 1 ≤ r → |g r - c| ≤ h r := by
  have j : Cauchy (map g atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε p
    let S := {r : ℝ | 1 ≤ r ∧ h r < ε/2}
    have v : S ∈ (atTop : Filter ℝ) :=
      inter_mem (Ici_mem_atTop 1) (e.eventually (gt_mem_nhds (half_pos p)))
    refine ⟨g '' S,Filter.image_mem_map v,?_⟩
    rintro _ ⟨r,⟨i,u⟩,rfl⟩ _ ⟨s,⟨k,w⟩,rfl⟩
    rw [Real.dist_eq]
    exact (a i k).trans_lt (by linarith)
  obtain ⟨c,l⟩ := CompleteSpace.complete j
  change Tendsto g atTop (𝓝 c) at l
  refine ⟨c,l,?_⟩
  intro r i
  have w : Tendsto (fun s => h r + h s) atTop (𝓝 (h r)) := by
    simpa using e.const_add (h r)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub l).abs w
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s k using a i k

theorem flat_limit (u : 0 < η) (p : 0 < q) (h : Approx f g d η K q C) :
    ∃ c : ℝ, Tendsto g atTop (𝓝 c) ∧ ∀ r : ℝ, 1 ≤ r → |g r - c| ≤ K*r^(-η) := by
  apply converge _ (fun i j => comparison p h i j)
  simpa using (tendsto_rpow_neg_atTop u).const_mul K

end Continuum.TwoScaleLimit
