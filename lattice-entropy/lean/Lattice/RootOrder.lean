module

public import Lattice.OrderCost
public import Lattice.RootCompact

/-!
# Cancellation of the shared interior before inserting active sites
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
namespace Lattice.RootOrder

variable {d : Type*} [Fintype d] [LinearOrder d]
  {q : Finset (d → ℤ) → ℝ} (r : Rule q)

def before (φ : (d → ℤ) →+ ℝ) (A V W : Set (d → ℤ)) :=
  {h | h ∈ A ∧ (h ∉ V ∨ h ∈ W ∧ h ∈ lower φ)}

def charge (φ : (d → ℤ) →+ ℝ) (A V W : Set (d → ℤ)) :=
  if 0 ∈ A then r.γ (before φ A V W) else 0

theorem bounded (φ : (d → ℤ) →+ ℝ) (A V W : Set (d → ℤ)) :
    |charge r φ A V W| ≤ r.K := by
  unfold charge
  split
  · exact r.capped _
  · simpa using r.k0

def score (φ : (d → ℤ) →+ ℝ) (A V W : Finset (d → ℤ)) (m : d → ℤ) :=
  charge r φ (view m A) (view m V) (view m W)

theorem partial_sum (φ : (d → ℤ) →+ ℝ) (A V W : Finset (d → ℤ)) (sub : W ⊆ V) :
    ∑ m ∈ W, score r φ A V W m = q ((A \ V) ∪ (W ∩ A)) - q (A \ V) := by
  have t := telescope (fun S => q ((A \ V) ∪ S)) (injective φ) (W ∩ A)
  rw [Finset.union_empty] at t
  rw [t,← Finset.filter_mem_eq_inter,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro m hm
  unfold score charge
  have g : 0 ∈ view m A ↔ m ∈ A := by simp [view]
  by_cases a : m ∈ A
  · rw [ite_eq_left (g.mpr a),ite_eq_left a,Finset.filter_mem_eq_inter]
    let P := past (key φ) (W ∩ A) m
    have o : m ∉ (A \ V) ∪ P := by
      simp [sub hm,P,outside]
    have s : before φ (view m A) (view m V) (view m W) = view m ((A \ V) ∪ P) := by
      ext h
      simp only [before,view,mem_ofPred_eq,Finset.mem_union,Finset.mem_sdiff,P,
        past,Finset.mem_filter,Finset.mem_inter,rooted]
      tauto
    rw [s,← r.finite _ _ o]
    simp only [cost,Finset.union_insert,P]
  · rw [ite_eq_right (mt g.mp a),ite_eq_right a]

theorem all_sum (φ : (d → ℤ) →+ ℝ) (A V : Finset (d → ℤ)) :
    ∑ m ∈ V, score r φ A V V m = q A - q (A \ V) := by
  rw [partial_sum r φ A V V (Finset.Subset.refl _)]
  congr 2
  ext m
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

theorem difference (φ : (d → ℤ) →+ ℝ) {A B V : Finset (d → ℤ)}
    (same : changes A B V) :
    ∑ m ∈ V, (score r φ A V V m - score r φ B V V m) = q A - q B := by
  have e : A \ V = B \ V := by
    ext m
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨a,b⟩ => ⟨(same m b).mp a,b⟩,fun ⟨a,b⟩ => ⟨(same m b).mpr a,b⟩⟩
  rw [Finset.sum_sub_distrib,all_sum,all_sum,e]
  ring

#print axioms difference

end Lattice.RootOrder
