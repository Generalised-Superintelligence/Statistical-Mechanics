module

public import Lattice.PatternAverageCell
public import Lattice.Pattern

/-! A finite occupation pattern on a bounded measurable spatial window. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Pattern Lattice.ConvexSample Lattice.ShiftTrace
namespace Lattice.PatternAverage

variable {d : Type*} [Fintype d]
abbrev G (d : Type*) := d → ℤ
abbrev E (d : Type*) := d → ℝ

def spatialPattern (U : Set (E d)) (B : Finset (G d)) (h : G d → G d) (x : E d) :=
    B.filter fun i => x + latticeCast (h i) ∈ U

def spatialValue (U : Set (E d)) (q : Finset (G d) → ℝ)
    (B : Finset (G d)) (h : G d → G d) (x : E d) :=
    q (spatialPattern U B h x) - (if x∈U then 1 else 0)*q B

theorem pattern_measurable {U : Set (E d)} (hm : MeasurableSet U)
    (B : Finset (G d)) (h : G d → G d) (q : Finset (G d) → ℝ) :
    Measurable (fun x => q (spatialPattern U B h x)) := by
  induction B using Finset.induction_on generalizing q with
  | empty => simp [spatialPattern]
  | @insert i B hi ih =>
    have eq : (fun x => q (spatialPattern U (insert i B) h x)) =
        (fun x => if x + latticeCast (h i) ∈ U then q (insert i (spatialPattern U B h x))
          else q (spatialPattern U B h x)) := by
      funext x
      unfold spatialPattern
      rw [Finset.filter_insert]
      split <;> simp_all
    rw [eq]
    exact Measurable.ite (hm.preimage (measurable_id.add_const _))
      (ih (fun V => q (insert i V))) (ih q)

theorem spatialValue_measurable {U : Set (E d)} (hm : MeasurableSet U)
    (q : Finset (G d) → ℝ) (B : Finset (G d)) (h : G d → G d) :
    Measurable (spatialValue U q B h) := by
  apply (pattern_measurable hm B h q).sub
  exact (Measurable.ite hm measurable_const measurable_const).mul_const _

omit [Fintype d] in
theorem spatialValue_bound (U : Set (E d)) (q : Finset (G d) → ℝ)
    (B : Finset (G d)) (h : G d → G d) (x : E d) :
    |spatialValue U q B h x| ≤ (∑ V ∈ B.powerset, |q V|) + |q B| := by
  have h₁ : |q (spatialPattern U B h x)| ≤ ∑ V ∈ B.powerset, |q V| :=
    Finset.single_le_sum (fun s _ => abs_nonneg (q s))
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have h₂ : |(if x∈U then 1 else 0)*q B| ≤ |q B| := by
    split <;> simp
  exact (abs_sub ..).trans (add_le_add h₁ h₂)

theorem spatialValue_integrable {U : Set (E d)} (hm : MeasurableSet U) (hf : volume U < ⊤)
    (q : Finset (G d) → ℝ) (hq : q ∅ = 0)
    (B : Finset (G d)) (h : G d → G d) :
    Integrable (spatialValue U q B h) := by
  let V : G d → Set (E d) := fun i => (fun x => x + latticeCast (h i)) ⁻¹' U
  let K := U ∪ ⋃ i ∈ B, V i
  have hV (i : G d) : MeasurableSet (V i) := hm.preimage (measurable_id.add_const _)
  have hK : MeasurableSet K := hm.union (B.measurableSet_biUnion fun i _ => hV i)
  have hsize (i : G d) : volume (V i) = volume U :=
    (measurePreserving_add_right volume (latticeCast (h i))).measure_preimage hm.nullMeasurableSet
  have hfin : volume K < ⊤ := by
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hf,?_⟩)
    refine (measure_biUnion_finset_le B V).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)
    rw [hsize]
    exact hf
  let C := (∑ V ∈ B.powerset, |q V|) + |q B|
  have hc : IntegrableOn (fun _ : E d => C) K := integrableOn_const hfin.ne
  have hi : IntegrableOn (spatialValue U q B h) K := by
    refine hc.mono' (spatialValue_measurable hm q B h).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact spatialValue_bound U q B h x
  have hz (x : E d) (hx : x ∉ K) : spatialValue U q B h x = 0 := by
    have hu : x ∉ U := fun k => hx (Or.inl k)
    have hb : spatialPattern U B h x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,hu'⟩ := Finset.mem_filter.mp hi
      exact hx (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hu'⟩⟩))
    simp [spatialValue,hb,hu,hq]
  refine ((integrable_indicator_iff hK).mpr hi).congr ?_
  exact ae_of_all _ fun x => by by_cases hx : x ∈ K
                                · rw [indicator_of_mem hx]
                                · rw [indicator_of_notMem hx,hz x hx]

theorem sampled_value {D : Set (E d)} (bnd : Bornology.IsBounded D) (L : ℝ)
    (q : Finset (G d) → ℝ) (B : Finset (G d)) (h : G d → G d)
    {θ : E d} (hθ : θ ∈ unitCell) (m : G d) :
    localValue q B h (sites bnd L θ) m =
      spatialValue (L • D) q B h (latticeCast m+θ) := by
  have hp : pattern B h (sites bnd L θ) m =
      spatialPattern (L • D) B h (latticeCast m+θ) := by
    ext i
    rw [pattern,spatialPattern,Finset.mem_filter,Finset.mem_filter,sampled bnd L θ hθ,
      map_add,add_right_comm]
  simp only [localValue,spatialValue,hp,hit,sampled bnd L θ hθ]

theorem mean_eq {D : Set (E d)} (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0<L) (q : Finset (G d) → ℝ) (hq : q ∅=0)
    (B : Finset (G d)) (h : G d → G d) :
    ShiftTrace.mean (Pattern.score q B h) (sites bnd L) =
      ∫ x, spatialValue (L • D) q B h x := by
  have hi := spatialValue_integrable (op.smul₀ p.ne').measurableSet
    (bnd.smul₀ L).measure_lt_top q hq B h
  rw [← periodization _ hi]
  refine setIntegral_congr_fun ShiftTrace.cell_measurable fun θ hθ => ?_
  exact tsum_congr (sampled_value bnd L q B h hθ)

#print axioms spatialValue_integrable
#print axioms mean_eq

end Lattice.PatternAverage
