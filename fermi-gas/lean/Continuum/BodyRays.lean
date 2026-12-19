module

public import Continuum.FirstVariation
public import Continuum.RayDeficit

/-!
# Averaged ray expansion for an actual convex body

The directional law can be any finite measure pushed forward by a
measurable map into the unit ball. A common interior ball of the body
controls all remainders. The leading coefficient is the derivative of
the translated-volume loss at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Pointwise
open Continuum.Dilation Continuum.FirstVariation Continuum.RayDeficit
namespace Continuum.BodyRays

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} {v c : E} {b : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem direction (op : IsOpen S) (hc : c ∈ S) (v : E) :
    ∃ b : ℝ, 0 < b ∧ c + b • v ∈ S := by
  have a : Tendsto (fun t : ℝ => c + t • v) (𝓝[>] 0) (𝓝 (c + (0:ℝ) • v)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
  have m := a.eventually (op.mem_nhds (by simpa using hc))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and m).exists

theorem directional_limit (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (v : E) :
    Tendsto (fun t : ℝ => loss μ S (t • v) / t) (𝓝[>] 0) (𝓝 (variation μ S v)) := by
  obtain ⟨b,p,hb⟩ := direction op hc v
  exact derivative cv op fin hc hb p

theorem measurable_loss (μ : Measure E) [μ.IsAddHaarMeasure] (m : MeasurableSet S) :
    Measurable (loss μ S) := by
  let A := {z : E × E | z.2 ∈ S ∧ z.1 + z.2 ∉ S}
  have ma : MeasurableSet A :=
    (m.preimage measurable_snd).inter (m.preimage (measurable_fst.add measurable_snd)).compl
  exact (measurable_measure_prodMk_left (ν := μ) ma).ennreal_toReal

theorem measurable_variation (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤) (hc : c ∈ S) :
    Measurable (variation μ S) := by
  apply measurable_of_tendsto_metrizable' (f := fun t : ℝ => fun v : E =>
    loss μ S (t • v) / t) (𝓝[>] 0)
  · exact fun t => ((measurable_loss μ op.measurableSet).comp
      (measurable_const.smul measurable_id)).div_const t
  · exact tendsto_pi_nhds.mpr (directional_limit cv op fin hc)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem inside_ball (pb : 0 < b) (ball : Metric.closedBall c b ⊆ S) (hv : ‖v‖ ≤ 1) :
    c + b • v ∈ S := by
  apply ball
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg pb.le]
  exact mul_le_of_le_one_right pb.le hv

variable {I : Type*} [MeasurableSpace I] (ν : Measure I) [IsFiniteMeasure ν] {u : I → E}

theorem expansion (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (pb : 0 < b) (ball : Metric.closedBall c b ⊆ S) (meas : Measurable u)
    (unit : ∀ i, ‖u i‖ ≤ 1) {L : ℝ} (hL : 1 ≤ L) :
    |L ^ (1 - (Module.finrank ℝ E:ℝ)) *
      (∫ i, (∫ t in Ioi (1:ℝ), loss μ (L • S) (t • u i) / t ^ 2) ∂ν)
      - (∫ i, variation μ S (u i) ∂ν) * Real.log L
      - (∫ i, finitePart (fun t => loss μ S (t • u i)) (variation μ S (u i)) ∂ν)| ≤
        (remainder μ S b / L) * ν.real univ := by
  have hc := ball (Metric.mem_closedBall_self pb.le)
  let D := fun i (t : ℝ) => loss μ S (t • u i)
  have m : Measurable (Function.uncurry D) :=
    (measurable_loss μ op.measurableSet).comp
      (measurable_snd.smul (meas.comp measurable_fst))
  have vm := (measurable_variation cv op fin hc).comp meas
  have bound (i : I) (t : ℝ) (_ : 0 < t) : |D i t| ≤ μ.real S := by
    rw [abs_of_nonneg (show 0 ≤ D i t from measureReal_nonneg)]
    exact measureReal_mono sdiff_subset fin.ne
  have q (i : I) (t : ℝ) (pt : t ∈ Ioc (0:ℝ) 1) :
      |D i t - t * variation μ S (u i)| ≤ remainder μ S b * t ^ 2 :=
    quadratic cv op fin hc (inside_ball pb ball (unit i)) pb pt.1
  have r := normalized_geometric_error ν m vm bound q hL (Module.finrank ℝ E)
  have eq (i : I) (t : ℝ) :
      loss μ (L • S) (t • u i) = L ^ (Module.finrank ℝ E:ℝ) * D i (t/L) := by
    rw [scaling μ (zero_lt_one.trans_le hL),smul_smul,Real.rpow_natCast,mul_comm L⁻¹,
      ← div_eq_mul_inv]
  simp_rw [eq]
  exact r

end Continuum.BodyRays
