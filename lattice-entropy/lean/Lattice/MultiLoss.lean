module

public import Lattice.MultiLossCore

/-!
# First variation of the simultaneous translation deficit
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.Band (Window)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
namespace Lattice.MultiLoss

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E} {S : Finset (Patch D.region)}

/-- The error in the first variation is linear in the displacement scale,
uniformly over all finite translation families with bounded radius. -/
theorem uniform (a : Partition S) {R : ℝ} (p : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ V : Finset E,
      (∀ v ∈ V, ‖v‖ ≤ R) →
      |loss D.region (V.image (fun v => t • v))/t - ∫ u, peak V u ∂area a| ≤ C*t := by
  obtain ⟨C,c,q⟩ := Continuum.SurfaceTransfer.bound a p (fun P => (P.K:ℝ)*R^2)
  refine ⟨C,c,?_⟩
  filter_upwards [self_mem_nhdsWithin,q,Continuum.ShiftLayer.small S R] with t k h b
  intro V w
  rw [← mass]
  exact h k.le (mul_one t).le (layer D V k w) (peak_continuous V)
    (fun P j => fits P V k p w (b P j))

theorem fixed (a : Partition S) (V : Finset E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      |loss D.region (V.image (fun v => t • v))/t - ∫ u, peak V u ∂area a| ≤ C*t := by
  let R := 1 + ∑ v ∈ V, ‖v‖
  have p : 0 < R := by unfold R; positivity
  obtain ⟨C,c,q⟩ := uniform a p
  refine ⟨C,c,q.mono (fun t h => h V ?_)⟩
  intro v hv
  have j := Finset.single_le_sum (f := fun v : E => ‖v‖)
    (fun _ _ => norm_nonneg _) hv
  exact j.trans (le_add_of_nonneg_left zero_le_one)

theorem quadratic_error (a : Partition S) (V : Finset E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      |loss D.region (V.image (fun v => t • v)) - t*(∫ u, peak V u ∂area a)| ≤ C*t^2 := by
  obtain ⟨C,c,g⟩ := fixed a V
  refine ⟨C,c,?_⟩
  filter_upwards [g,self_mem_nhdsWithin] with t h k
  have p : 0 < t := k
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p] at h
  simpa only [pow_two,mul_assoc,mul_comm t] using h

theorem limit (a : Partition S) (V : Finset E) :
    Tendsto (fun t : ℝ => loss D.region (V.image (fun v => t • v))/t)
      (𝓝[>] 0) (𝓝 (∫ u, peak V u ∂area a)) := by
  obtain ⟨C,c,h⟩ := fixed a V
  have w : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_right nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul C)
  rw [Metric.tendsto_nhds]
  intro ε p
  filter_upwards [h,w.eventually (gt_mem_nhds p)] with t j k
  rw [Real.dist_eq]
  exact j.trans_lt k

theorem linear_of_variation {K : ℝ} (h : Continuum.WindowVariation.Variation D K)
    (V : Finset E) {t : ℝ} (p : 0 ≤ t) :
    loss D.region (V.image (fun v => t • v)) ≤ |K| *t*(∑ v ∈ V, ‖v‖) := by
  rw [loss,exit_scaled]
  refine (measureReal_biUnion_finset_le V _).trans ?_
  calc
    _ ≤ ∑ v ∈ V, K*‖t • v‖ := Finset.sum_le_sum (fun v _ =>
      Continuum.ProjectedArea.linear h (t • v))
    _ ≤ ∑ v ∈ V, |K| *t*‖v‖ := by
      apply Finset.sum_le_sum
      intro v hv
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ = _ := by rw [Finset.mul_sum]

/-- A global linear bound whose constant depends only on the cut, with
no bound on the number or size of the translations. -/
theorem linear (s : Smooth D.region) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Finset E) (t : ℝ), 0 ≤ t →
      loss D.region (V.image (fun v => t • v)) ≤ C*t*(∑ v ∈ V, ‖v‖) := by
  obtain ⟨K,h⟩ := Continuum.TubeVariation.smooth s
  exact ⟨|K|,abs_nonneg _,fun V _ p => linear_of_variation h V p⟩

/-- First variation stated directly for a bounded open region. -/
theorem first_variation {U : Set E} (o : IsOpen U) (b : Bornology.IsBounded U)
    {S : Finset (Patch U)} (a : Partition S) (V : Finset E) :
    Tendsto (fun t : ℝ => loss U (V.image (fun v => t • v))/t)
      (𝓝[>] 0) (𝓝 (∫ u, peak V u ∂area a)) := by
  let D : Window E := ⟨U,o.measurableSet,b⟩
  exact limit (D := D) a V

theorem linear_bound {U : Set E} (o : IsOpen U) (b : Bornology.IsBounded U)
    (s : Smooth U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Finset E) (t : ℝ), 0 ≤ t →
      loss U (V.image (fun v => t • v)) ≤ C*t*(∑ v ∈ V, ‖v‖) := by
  let D : Window E := ⟨U,o.measurableSet,b⟩
  exact linear (D := D) s

end Lattice.MultiLoss
