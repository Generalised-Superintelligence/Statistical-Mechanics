module

public import Continuum.OrderedBlocks

/-!
# Cancellation of integrated higher responses

The empty response has a nonintegrable tail. A nonempty set of labels
replaces it by an integrable function. One further nonzero shift then
makes the response an exact difference of two integrable translates.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.OrderedBlocks Set
namespace Continuum.EdgeCancellation

theorem profile (x : ℝ) : occupation x = sigmoid (-x) := by
  rw [occupation,sigmoid_def,neg_neg]

theorem decay (x : ℝ) : sigmoid x ≤ exp x := by
  have h := sigmoid_mul_rexp_neg (-x)
  rw [neg_neg] at h
  exact h.symm.le.trans (mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _))

theorem envelope (x : ℝ) : ‖occupation x‖ ≤ 1 := by
  rw [profile,Real.norm_eq_abs,abs_of_nonneg (sigmoid_nonneg _)]
  exact sigmoid_le_one _

theorem measurable : Measurable occupation := by unfold occupation; fun_prop

theorem pair (t : ℝ) :
    Integrable (fun p => occupation p * (1-occupation (p+t))) := by
  have e (p : ℝ) : 1-occupation (p+t) = sigmoid (p+t) := by
    rw [profile,sigmoid_neg,sub_sub_cancel]
  simp_rw [e,profile]
  rw [← integrableOn_univ,← show Iic (0:ℝ) ∪ Ioi 0 = Set.univ from Iic_union_Ioi,integrableOn_union]
  constructor
  · refine ((integrableOn_exp_Iic 0).mul_const (exp t)).mono' (by fun_prop)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sigmoid_nonneg _) (sigmoid_nonneg _)),
      ← exp_add]
    exact (mul_le_of_le_one_left (sigmoid_nonneg _) (sigmoid_le_one _)).trans (decay _)
  refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sigmoid_nonneg _) (sigmoid_nonneg _))]
  exact (mul_le_of_le_one_right (sigmoid_nonneg _) (sigmoid_le_one _)).trans (decay _)

variable {ι : Type*} [DecidableEq ι] (u : ι → ℝ) (s : Finset ι) (p : ℝ)

theorem split (h : s.Nonempty) :
    response u s p =
      occupation p * (1-occupation (shift u s p)) -
      occupation p * ∑ b ∈ (parts s).erase s, response u (s\b) (shift u b p) := by
  have v : s ∈ parts s := Finset.mem_erase.mpr ⟨h.ne_empty,Finset.mem_powerset.mpr le_rfl⟩
  rw [expand,← Finset.sum_erase_add _ (fun b => response u (s\b) (shift u b p)) v,
    Finset.sdiff_self,OrderedBlocks.empty]
  ring

theorem integrable (h : s.Nonempty) : Integrable (response u s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have e : Integrable (fun p => ∑ b ∈ (parts s).erase s, response u (s\b) (shift u b p)) := by
      refine integrable_finsetSum _ fun b l => ?_
      obtain ⟨k,q⟩ := Finset.mem_erase.mp l
      have g : (s\b).Nonempty := Finset.sdiff_nonempty.mpr (fun z => k
        (Finset.Subset.antisymm (Finset.mem_powerset.mp (Finset.mem_erase.mp q).2) z))
      exact (ih (s\b) (smaller s q) g).comp_add_right (∑ i ∈ b, u i)
    rw [funext (fun p => split u s p h)]
    exact (pair _).sub (e.bdd_mul measurable.aestronglyMeasurable (ae_of_all _ envelope))

theorem cancel {i : ι} (g : i ∉ s) (h : s.Nonempty) (q : u i ≠ 0) :
    (∫ x, response u (insert i s) x) = 0 := by
  apply mul_left_cancel₀ (factor_ne q)
  rw [mul_zero,← integral_const_mul]
  simp_rw [fun p => difference u s p g]
  rw [integral_sub (integrable u s h) ((integrable u s h).comp_add_right _),
    integral_add_right_eq_self,sub_self]

theorem higher (h : 2 ≤ s.card) (q : ∃ i ∈ s, u i ≠ 0) :
    (∫ x, response u s x) = 0 := by
  obtain ⟨i,g,w⟩ := q
  have e : (s.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem g]
    omega
  simpa only [Finset.insert_erase g] using
    cancel u (s.erase i) (Finset.notMem_erase _ _) e w

end Continuum.EdgeCancellation
