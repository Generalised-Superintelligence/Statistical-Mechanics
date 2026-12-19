module

public import Continuum.CyclicMinimum

/-! Maximal partial sums of ordered blocks, with the initial zero included. -/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Finset
open Continuum.MarkedMinimum
namespace Lattice.ColdCumulant

variable {ι : Type*}

abbrev levels (u : ι → ℝ) (p : ℝ) (l : List (Finset ι)) :=
  Continuum.MarkedPartitions.levels u p l

theorem zero_mem_levels (u : ι → ℝ) (l : List (Finset ι)) :
    0 ∈ levels u 0 l := by
  unfold levels
  rw [Continuum.CyclicMinimum.zero]
  simp

/-- The maximum is over every block endpoint, including the initial zero. -/
def peak (u : ι → ℝ) (l : List (Finset ι)) : ℝ :=
  (levels u 0 l).toFinset.sup' ⟨0, List.mem_toFinset.mpr (zero_mem_levels u l)⟩ id

theorem peak_mem_levels (u : ι → ℝ) (l : List (Finset ι)) :
    peak u l ∈ levels u 0 l := by
  obtain ⟨a,ha,eq⟩ := Finset.exists_mem_eq_sup'
    (s := (levels u 0 l).toFinset) ⟨0,List.mem_toFinset.mpr (zero_mem_levels u l)⟩ id
  change peak u l = a at eq
  rw [eq]
  exact List.mem_toFinset.mp ha

theorem level_le_peak {u : ι → ℝ} {l : List (Finset ι)} {t : ℝ}
    (ht : t ∈ levels u 0 l) : t ≤ peak u l :=
  Finset.le_sup' id (List.mem_toFinset.mpr ht)

theorem peak_nonneg (u : ι → ℝ) (l : List (Finset ι)) : 0 ≤ peak u l :=
  level_le_peak (zero_mem_levels u l)

theorem peak_le {u : ι → ℝ} {l : List (Finset ι)} {t : ℝ}
    (h : ∀ x ∈ levels u 0 l, x ≤ t) : peak u l ≤ t :=
  h _ (peak_mem_levels u l)

theorem peak_eq_of_mem {u v : ι → ℝ} {l t : List (Finset ι)}
    (h : ∀ x, x ∈ levels u 0 l ↔ x ∈ levels v 0 t) :
    peak u l = peak v t :=
  le_antisymm (level_le_peak ((h _).mp (peak_mem_levels u l)))
    (level_le_peak ((h _).mpr (peak_mem_levels v t)))

theorem peak_eq_vertex (u : ι → ℝ) (l : List (Finset ι)) :
    peak u l = Finset.univ.sup' Finset.univ_nonempty (vertex u l) := by
  apply le_antisymm
  · have h := peak_mem_levels u l
    unfold levels at h
    rw [levels_eq] at h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    simp only [zero_add] at hi
    rw [← hi]
    exact Finset.le_sup' _ (Finset.mem_univ _)
  · apply Finset.sup'_le
    intro i _
    apply level_le_peak
    unfold levels
    rw [levels_eq]
    exact List.mem_ofFn.mpr ⟨i, by simp⟩

theorem peak_eq_prefix (u : ι → ℝ) (l : List (Finset ι)) :
    peak u l = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (l.length+1) => ((l.take i.val).map fun b => ∑ j ∈ b, u j).sum) := by
  rw [peak_eq_vertex]
  simp only [vertex_eq]

theorem prefix_le_peak (u : ι → ℝ) (l : List (Finset ι)) (k : ℕ) (hk : k ≤ l.length) :
    ((l.take k).map fun b => ∑ j ∈ b, u j).sum ≤ peak u l := by
  rw [peak_eq_prefix]
  exact Finset.le_sup' (fun i : Fin (l.length+1) => ((l.take i.val).map fun b => ∑ j ∈ b, u j).sum)
    (Finset.mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (l.length+1)))

theorem vertex_scale (u : ι → ℝ) (t : ℝ) (l : List (Finset ι))
    (i : Fin (l.length+1)) :
    vertex (fun j => t*u j) l i = t * vertex u l i := by
  rw [vertex_eq,vertex_eq]
  simp_rw [← Finset.mul_sum]
  exact List.sum_map_mul_left ..

theorem sum_mem_levels (u : ι → ℝ) (l : List (Finset ι)) :
    (l.map fun b => ∑ i ∈ b, u i).sum ∈ levels u 0 l := by
  unfold levels
  rw [levels_eq]
  exact List.mem_ofFn.mpr ⟨⟨l.length,Nat.lt_succ_self _⟩,by simp [vertex_eq]⟩

theorem peak_shift {u v : ι → ℝ} {l t : List (Finset ι)} (c : ℝ)
    (h : ∀ x, x ∈ levels u 0 l ↔ x-c ∈ levels v 0 t) :
    peak u l = c + peak v t := by
  apply le_antisymm
  · have h1 := level_le_peak ((h _).mp (peak_mem_levels u l))
    linarith
  · have ht : c+peak v t ∈ levels u 0 l := (h _).mpr (by
      rw [add_sub_cancel_left]; exact peak_mem_levels v t)
    exact level_le_peak ht

#print axioms peak_eq_vertex

end Lattice.ColdCumulant
