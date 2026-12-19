module

public import Continuum.ThresholdMinimum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Independence.Basic

/-!
# Undoing order statistics of a finite family

Integrating the sum over all permutations on the strict ordering
simplex recovers the original expectation, without a factorial.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set Function ProbabilityTheory
open scoped BigOperators
open Continuum.LogisticLaw Continuum.ThresholdMinimum
namespace Continuum.SortThresholds

theorem diffuse (p : ℝ) : ∀ᵐ t ∂law, p ≠ t := by
  rw [law]
  apply (ae_map_iff LogisticLaw.measurable.aemeasurable (p := fun t => p ≠ t)
    (measurableSet_eq_fun measurable_const measurable_id).compl).mpr
  have k : ∀ᵐ x ∂unit, sigmoid p ≠ x := by
    rw [ae_iff]
    simp [unit]
  filter_upwards [k,show ∀ᵐ x ∂unit, x ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
    with x e g
  exact fun h => e ((congrArg sigmoid h).trans (inverse g))

variable {α β : Type*} [Fintype α] [Fintype β]

theorem independent : iIndepFun (fun i : α => fun x : α → ℝ => x i) (iid α) :=
  iIndepFun_pi (μ := fun _ : α => law) (X := fun _ => id) (fun _ => aemeasurable_id)

theorem coordinate (i : α) : (iid α).map (fun x => x i) = law :=
  (measurePreserving_eval (fun _ : α => law) i).map_eq

theorem project (e : β → α) (h : Injective e) :
    MeasurePreserving (fun x : α → ℝ => x ∘ e) (iid α) (iid β) := by
  refine ⟨by fun_prop,?_⟩
  have w := (independent.precomp h).map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)
  simp only [coordinate] at w
  exact w

theorem distinct : ∀ᵐ x ∂iid α, Injective x := by
  have pair : ∀ᵐ z ∂law.prod law, z.1 ≠ z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
      (ae_of_all _ fun p => diffuse p)
  have a (i j : α) : ∀ᵐ x ∂iid α, x i = x j → i = j := by
    by_cases e : i = j
    · exact ae_of_all _ fun _ _ => e
    have h : MeasurePreserving (fun x : α → ℝ => (x i,x j)) (iid α) (law.prod law) := by
      refine ⟨by fun_prop,?_⟩
      rw [(independent.indepFun e).map_prod_eq_prod_map_map
        (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable,
        coordinate,coordinate]
    filter_upwards [h.quasiMeasurePreserving.ae pair] with x w
    exact fun r => (w r).elim
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => a i j

variable {n : ℕ}

def cone (n : ℕ) := {x : Fin n → ℝ | StrictMono x}

theorem measurable_cone : MeasurableSet (cone n) := by
  have a : cone n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
    ext x
    simp [cone,StrictMono]
  rw [a]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem unique {x : Fin n → ℝ} (h : Injective x) (σ : Equiv.Perm (Fin n)) :
    x ∘ σ ∈ cone n ↔ σ = Tuple.sort x := by
  constructor
  · intro w
    have v := Tuple.comp_sort_eq_comp_iff_monotone.mpr (show StrictMono (x ∘ σ) from w).monotone
    exact Equiv.ext fun j => h (congrFun v j)
  rintro rfl
  exact (Tuple.monotone_sort x).strictMono_of_injective (h.comp (Tuple.sort x).injective)

theorem pull {f : (β → ℝ) → ℝ} (hf : Integrable f (iid β))
    (e : β → α) (he : Injective e) :
    (∫ x, f (x ∘ e) ∂iid α) = ∫ y, f y ∂iid β := by
  have h := project e he
  have k := integral_map h.measurable.aemeasurable
    (f := f) (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [h.map_eq] at k
  exact k.symm

open scoped Classical

theorem change (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (iid (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    (∫ x in cone n, f (x ∘ σ) ∂iid (Fin n)) =
      ∫ x, if x ∘ σ.symm ∈ cone n then f x else 0 ∂iid (Fin n) := by
  classical
  let g (x : Fin n → ℝ) := f (x ∘ σ)
  have h : Integrable g (iid (Fin n)) :=
    ((project σ σ.injective).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← integral_indicator measurable_cone,
    ← pull (h.indicator measurable_cone) σ.symm σ.symm.injective]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [indicator,g,Function.comp_assoc]

theorem unsort (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (iid (Fin n))) :
    (∫ x in cone n, ∑ σ : Equiv.Perm (Fin n), f (x ∘ σ) ∂iid (Fin n)) =
      ∫ x, f x ∂iid (Fin n) := by
  classical
  have a (σ : Equiv.Perm (Fin n)) :
      Integrable (fun x : Fin n → ℝ => f (x ∘ σ)) (iid (Fin n)) :=
    ((project σ σ.injective).integrable_comp hf.aestronglyMeasurable).mpr hf
  have b (σ : Equiv.Perm (Fin n)) : Integrable
      (fun x : Fin n → ℝ => if x ∘ σ.symm ∈ cone n then f x else 0) (iid (Fin n)) := by
    have v : Measurable (fun x : Fin n → ℝ => x ∘ σ.symm) := (project _ σ.symm.injective).measurable
    exact hf.indicator (v measurable_cone)
  rw [integral_finsetSum _ (fun σ _ => (a σ).integrableOn)]
  simp_rw [change f hf]
  rw [← integral_finsetSum _ (fun σ _ => b σ)]
  apply integral_congr_ae
  filter_upwards [distinct] with x h
  have k (σ : Equiv.Perm (Fin n)) : x ∘ σ.symm ∈ cone n ↔ σ = (Tuple.sort x).symm := by
    rw [unique h]
    exact ⟨fun e => by rw [← e]; rfl,fun e => by rw [e];rfl⟩
  simp [k]

end Continuum.SortThresholds
