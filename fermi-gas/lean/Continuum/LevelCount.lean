module

public import Continuum.PositiveTrace

/-!
# The layer-cake formula for a summable positive spectrum
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
namespace Continuum.LevelCount

variable {ι : Type*} {e : ι → ℝ}

def mark (a : ℝ) : ℝ → ℝ := (Ioo 0 a).indicator (fun _ => 1)
def count (e : ι → ℝ) (t : ℝ) := ∑' i, mark (e i) t

theorem heavy (s : Summable e) {t : ℝ} (p : 0 < t) : {i | t < e i}.Finite := by
  have h := s.tendsto_cofinite_zero.eventually (gt_mem_nhds p)
  have v : {i | ¬ e i < t}.Finite := h
  exact v.subset fun _ g => not_lt_of_ge (le_of_lt g)

def above (s : Summable e) {t : ℝ} (p : 0 < t) := (heavy s p).toFinset

theorem mem {s : Summable e} {t : ℝ} {p : 0 < t} (i : ι) :
    i ∈ above s p ↔ t < e i := by simp [above]

theorem finite (s : Summable e) {t : ℝ} (p : 0 < t) :
    count e t = ((above s p).card:ℝ) := by
  rw [count,tsum_eq_sum (s := above s p)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))
      (fun i h => indicator_of_mem (show t ∈ Ioo 0 (e i) from ⟨p,(mem i).mp h⟩) _)]
    simp
  intro i u
  exact indicator_of_notMem (show t ∉ Ioo 0 (e i) from fun h => u ((mem i).mpr h.2)) _

theorem zero (e : ι → ℝ) {t : ℝ} (p : t ≤ 0) : count e t = 0 := by
  have h (i : ι) : mark (e i) t = 0 :=
    indicator_of_notMem (show t ∉ Ioo 0 (e i) from fun j => p.not_gt j.1) _
  simp [count,h]

theorem nonneg (e : ι → ℝ) (t : ℝ) : 0 ≤ count e t :=
  tsum_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem piece {a : ℝ} (p : 0 ≤ a) : (∫ x, mark a x) = a := by
  rw [mark,integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
    sub_zero,max_eq_left p,smul_eq_mul,mul_one]

theorem supported (e : ι → ℝ) (x : ℝ) :
    count e x = ∑' i : Function.support e, mark (e i) x := by
  symm
  refine tsum_subtype_eq_of_support_subset (f := fun i => mark (e i) x) ?_
  intro i k h
  exact k (by simp [mark,h])

theorem integral (s : Summable e) (p : ∀ i, 0 ≤ e i) :
    (∫ x, count e x) = ∑' i, e i := by
  let _ := s.countable_support.to_subtype
  have m (i : Function.support e) : Integrable (mark (e i)) := by
    exact (integrableOn_const (s := Ioo 0 (e i)) (by simp)).integrable_indicator measurableSet_Ioo
  have b (i : Function.support e) (x : ℝ) : ‖mark (e i) x‖ = mark (e i) x :=
    Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
  have u : Summable fun i : Function.support e => ∫ x, ‖mark (e i) x‖ := by
    simp_rw [b,piece (p _)]
    exact s.subtype _
  simp_rw [supported]
  rw [← integral_tsum_of_summable_integral_norm m u]
  simp_rw [piece (p _)]
  exact tsum_subtype_eq_of_support_subset Subset.rfl

theorem integrable (s : Summable e) (p : ∀ i, 0 ≤ e i) : Integrable (count e) := by
  by_cases v : ∀ i, e i = 0
  · have h : count e = 0 := by
      funext t
      simp [count,mark,v]
    rw [h]
    exact integrable_zero ..
  push Not at v
  obtain ⟨i,u⟩ := v
  by_contra k
  have h := integral_undef k
  rw [integral s p] at h
  exact u (le_antisymm ((s.le_tsum i (fun j _ => p j)).trans h.le) (p i))

end Continuum.LevelCount
