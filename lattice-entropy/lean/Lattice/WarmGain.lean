module

public import Lattice.WarmGainCore

/-!
# First variation and global linear bound for exterior entry sets
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.Band (Window finite)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Continuum.GraphLayer (Layer width)
open Lattice.MultiLoss (exit mark peak)
namespace Lattice.WarmGain

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E} {S : Finset (Patch D.region)} {t R : ℝ}

def gain (U : Set E) (V : Finset E) : ℝ := volume.real (exit Uᶜ V)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem entry_preimage (U : Set E) (v : E) :
    Continuum.Dilation.leave Uᶜ v = (fun x => x+v) ⁻¹' Continuum.Dilation.leave U (-v) := by
  ext x
  simp only [Continuum.Dilation.leave,Set.mem_sdiff,mem_compl_iff,mem_preimage,not_not,
    add_comm x v,neg_add_cancel_left,and_comm]

theorem entry_volume (D : Window E) (v : E) :
    volume.real (Continuum.Dilation.leave D.regionᶜ v) = Continuum.Dilation.loss volume D.region (-v) := by
  rw [entry_preimage,Measure.real,measure_preimage_add_right,Continuum.Dilation.loss,Measure.real]

theorem entry_finite (D : Window E) (v : E) : volume (Continuum.Dilation.leave D.regionᶜ v) < ⊤ := by
  rw [entry_preimage,measure_preimage_add_right]
  exact (measure_mono sdiff_subset).trans_lt (finite D)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measured (D : Window E) (V : Finset E) : MeasurableSet (exit D.regionᶜ V) := by
  rw [MultiLoss.exit_union]
  exact V.measurableSet_biUnion (fun v _ => D.measurable.compl.diff (D.measurable.compl.preimage (by fun_prop)))

theorem gain_finite (D : Window E) (V : Finset E) : volume (exit D.regionᶜ V) < ⊤ := by
  rw [MultiLoss.exit_union]
  exact (measure_biUnion_finset_le _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun v _ => entry_finite D v)

theorem mass (D : Window E) (V : Finset E) : (∫ x, mark D.regionᶜ V x) = gain D.region V :=
  integral_indicator_one (measured D V)

theorem layer (D : Window E) (V : Finset E) (p : 0 < t)
    (w : ∀ v ∈ V, ‖v‖ ≤ R) :
    Layer D.region R t 1 (mark D.regionᶜ (V.image (fun v => t • v))) := by
  have m := measured D (V.image (fun v => t • v))
  refine ⟨measurable_const.indicator m,(integrable_indicator_iff m).mpr
    (integrableOn_const (gain_finite D (V.image (fun v => t • v))).ne),?_,?_⟩
  · intro z
    by_cases h : z ∈ exit D.regionᶜ (V.image (fun v => t • v)) <;> simp [mark,h]
  intro z h
  have j : z ∈ exit D.regionᶜ (V.image (fun v => t • v)) :=
    of_not_not (fun k => h (indicator_of_notMem k _))
  obtain ⟨a,v,b,c⟩ := (MultiLoss.mem_scaled V).mp j
  have z' : dist (z+t • v) z ≤ t*R := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left (w v b) p.le
  have h := (Continuum.TubeVariation.crossing (y := z+t • v) a c le_rfl z').2
  simpa only [frontier_compl] using h

theorem uniform (a : Partition S) {R : ℝ} (p : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ V : Finset E,
      (∀ v ∈ V, ‖v‖ ≤ R) →
      |gain D.region (V.image (fun v => t • v))/t - ∫ u, peak (V.image Neg.neg) u ∂area a| ≤ C*t := by
  obtain ⟨C,c,q⟩ := Continuum.SurfaceTransfer.bound a p (fun P => (P.K:ℝ)*R^2)
  refine ⟨C,c,?_⟩
  filter_upwards [self_mem_nhdsWithin,q,Continuum.ShiftLayer.small S R] with t k h b
  intro V w
  rw [← mass]
  exact h k.le (mul_one t).le (layer D V k w) (MultiLoss.peak_continuous (V.image Neg.neg))
    (fun P j => fits P V k p w (b P j))

theorem fixed (a : Partition S) (V : Finset E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      |gain D.region (V.image (fun v => t • v))/t - ∫ u, peak (V.image Neg.neg) u ∂area a| ≤ C*t := by
  let R := 1 + ∑ v ∈ V, ‖v‖
  have p : 0 < R := by unfold R; positivity
  obtain ⟨C,c,q⟩ := uniform a p
  refine ⟨C,c,q.mono (fun t h => h V ?_)⟩
  intro v hv
  have j := Finset.single_le_sum (f := fun v : E => ‖v‖)
    (fun _ _ => norm_nonneg _) hv
  exact j.trans (le_add_of_nonneg_left zero_le_one)

theorem limit (a : Partition S) (V : Finset E) :
    Tendsto (fun t : ℝ => gain D.region (V.image (fun v => t • v))/t)
      (𝓝[>] 0) (𝓝 (∫ u, peak (V.image Neg.neg) u ∂area a)) := by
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
    gain D.region (V.image (fun v => t • v)) ≤ |K| *t*(∑ v ∈ V, ‖v‖) := by
  rw [gain,MultiLoss.exit_scaled]
  refine (measureReal_biUnion_finset_le V _).trans ?_
  calc
    _ ≤ ∑ v ∈ V, K*‖-(t • v)‖ := Finset.sum_le_sum (fun v _ => by
      rw [entry_volume]
      exact Continuum.ProjectedArea.linear h (-(t • v)))
    _ ≤ ∑ v ∈ V, |K| *t*‖v‖ := by
      apply Finset.sum_le_sum
      intro v hv
      rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ = _ := by rw [Finset.mul_sum]

theorem linear (s : Smooth D.region) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Finset E) (t : ℝ), 0 ≤ t →
      gain D.region (V.image (fun v => t • v)) ≤ C*t*(∑ v ∈ V, ‖v‖) := by
  obtain ⟨K,h⟩ := Continuum.TubeVariation.smooth s
  exact ⟨|K|,abs_nonneg _,fun V _ p => linear_of_variation h V p⟩

theorem first_variation {U : Set E} (o : IsOpen U) (b : Bornology.IsBounded U)
    {S : Finset (Patch U)} (a : Partition S) (V : Finset E) :
    Tendsto (fun t : ℝ => gain U (V.image (fun v => t • v))/t)
      (𝓝[>] 0) (𝓝 (∫ u, peak (V.image Neg.neg) u ∂area a)) := by
  let D : Window E := ⟨U,o.measurableSet,b⟩
  exact limit (D := D) a V

theorem linear_bound {U : Set E} (o : IsOpen U) (b : Bornology.IsBounded U)
    (s : Smooth U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Finset E) (t : ℝ), 0 ≤ t →
      gain U (V.image (fun v => t • v)) ≤ C*t*(∑ v ∈ V, ‖v‖) := by
  let D : Window E := ⟨U,o.measurableSet,b⟩
  exact linear (D := D) s

#print axioms first_variation
#print axioms linear_bound

end Lattice.WarmGain
