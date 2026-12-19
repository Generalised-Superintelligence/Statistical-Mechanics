module

public import Lattice.PlaneLimit
public import Lattice.TiedLayer
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

noncomputable section

namespace Lattice.PlaneCut

open MeasureTheory Filter Set
open scoped Topology
open Lattice.Crystal

variable {d : Type*} [Fintype d]

omit [Fintype d] in
private theorem surj_nonzero (g : (d → ℝ) →L[ℝ] ℝ) (hg : g ≠ 0) (t : ℝ) :
    ∃ w : d → ℝ, g w = t := by
  have h : ∃ v : d → ℝ, g v ≠ 0 := by
    by_contra! h
    apply hg
    ext v
    exact h v
  obtain ⟨v, hv⟩ := h
  refine ⟨(t / g v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

theorem null_fiber (g : (d → ℝ) →L[ℝ] ℝ) (hg : g ≠ 0) (t : ℝ) :
    volume {u : d → ℝ | g u = t} = 0 := by
  obtain ⟨w, hw⟩ := surj_nonzero g hg t
  have hker : g.toLinearMap.ker ≠ ⊤ := by
    intro h
    apply hg
    ext v
    have hv : v ∈ g.toLinearMap.ker := h ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hv
  have heq : {u : d → ℝ | g u = t} = (fun u : d → ℝ => u + -w) ⁻¹'
      (g.toLinearMap.ker : Set (d → ℝ)) := by
    ext u
    change (g u = t) ↔ (g.toLinearMap (u + -w) = 0)
    change (g u = t) ↔ (g (u + -w) = 0)
    rw [map_add, map_neg, hw]
    constructor <;> intro h <;> linarith
  rw [heq, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ hker

private def slab (g : (d → ℝ) →L[ℝ] ℝ) (b : d → ℤ) (c : ℝ) (k : ℕ) :
    Set (d → ℝ) := unitCell ∩ {u | |g (latticeCast b + u) - c| ≤ 1 / ((k : ℝ) + 1)}

private theorem slab_measurable (g : (d → ℝ) →L[ℝ] ℝ) (b : d → ℤ) (c : ℝ)
    (k : ℕ) : MeasurableSet (slab g b c k) := by
  apply Sandwich.cell_meas.inter
  exact measurableSet_le ((g.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const).abs.measurable measurable_const

private theorem slab_finite (g : (d → ℝ) →L[ℝ] ℝ) (b : d → ℤ) (c : ℝ)
    (k : ℕ) : volume (slab g b c k) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left (by rw [Sandwich.cell_volume]; simp)

set_option maxHeartbeats 1000000 in
private theorem slab_limit (g : (d → ℝ) →L[ℝ] ℝ) (hg : g ≠ 0) (b : d → ℤ)
    (c : ℝ) : Tendsto (fun k : ℕ => (volume (slab g b c k)).toReal) atTop (𝓝 0) := by
  have hanti : Antitone (slab g b c) := by
    intro i j hij u hu
    change u ∈ unitCell ∩ {u | |g (latticeCast b + u) - c| ≤ 1 / ((i : ℝ) + 1)}
    have hj : |g (latticeCast b + u) - c| ≤ 1 / ((j : ℝ) + 1) := hu.2
    refine ⟨hu.1, ?_⟩
    change |g (latticeCast b + u) - c| ≤ 1 / ((i : ℝ) + 1)
    apply hj.trans
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hnull : volume (⋂ k, slab g b c k) = 0 := by
    apply measure_mono_null _ (null_fiber g hg (c - g (latticeCast b)))
    intro u hu
    have hb : |g (latticeCast b + u) - c| ≤ 0 := by
      apply ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact Eventually.of_forall fun k => (mem_iInter.mp hu k).2
    have hzero := abs_nonpos_iff.mp hb
    change g u = c - g (latticeCast b)
    rw [map_add] at hzero
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := volume)
    (fun k => (slab_measurable g b c k).nullMeasurableSet) hanti
    ⟨0, slab_finite g b c 0⟩
  rw [hnull] at ht
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht

/-- The offsets within a small margin of a cut have uniformly small shift measure. -/
theorem small_bad (g : (d → ℝ) →L[ℝ] ℝ) (hg : g ≠ 0) (B : Finset (d → ℤ))
    (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ Bad : Set (d → ℝ), MeasurableSet Bad ∧
      (volume Bad).toReal ≤ δ ∧ volume Bad ≠ ⊤ ∧
      ∀ u ∈ unitCell, u ∉ Bad → ∀ b ∈ B, ε < |g (latticeCast b + u) - c| := by
  classical
  let η := δ / ((B.card : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have he : ∀ᶠ k : ℕ in atTop, ∀ b ∈ B, (volume (slab g b c k)).toReal < η :=
    (Finset.eventually_all B).2
      (fun b _ => (slab_limit g hg b c).eventually (Iio_mem_nhds hη))
  obtain ⟨k, hk⟩ := he.exists
  let Bad := ⋃ b ∈ B, slab g b c k
  refine ⟨1 / ((k : ℝ) + 1), by positivity, Bad, ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.biUnion B.finite_toSet.countable (fun b _ => slab_measurable g b c k)
  · calc
      (volume Bad).toReal ≤ ∑ b ∈ B, (volume (slab g b c k)).toReal :=
        measureReal_biUnion_finset_le B _
      _ ≤ ∑ _b ∈ B, η := Finset.sum_le_sum fun b hb => (hk b hb).le
      _ = (B.card : ℝ) * η := by simp
      _ ≤ δ := by
        dsimp [η]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
  · apply measure_ne_top_of_subset _ (s := unitCell) (by rw [Sandwich.cell_volume]; simp)
    intro u hu
    obtain ⟨b, hb⟩ := mem_iUnion.mp hu
    exact (mem_iUnion.mp hb).2.1
  · intro u hu hbad b hb
    apply lt_of_not_ge
    intro h
    exact hbad (mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, ⟨hu, h⟩⟩⟩)

end Lattice.PlaneCut
