module

public import Lattice.ColdCumulantPeak

/-! Rotation and reversal of closed block walks. -/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Finset
open Continuum.CyclicMinimum Continuum.OrderedBlocks Continuum.MarkedPartitions
namespace Lattice.ColdCumulant

variable {ι : Type*}

abbrev total (u : ι → ℝ) (l : List (Finset ι)) : ℝ :=
  (l.map fun b => ∑ i ∈ b, u i).sum

theorem total_neg (u : ι → ℝ) (l : List (Finset ι)) :
    total (-u) l = -total u l := by
  induction l with
  | nil => simp [total]
  | cons b l ih =>
    simp only [total,List.map_cons,List.sum_cons,Pi.neg_apply,Finset.sum_neg_distrib] at *
    rw [ih]
    ring

theorem peak_cons_closed (u : ι → ℝ) (b : Finset ι) (l : List (Finset ι))
    (h : (∑ i ∈ b, u i) + total u l = 0) :
    peak u (b::l) = (∑ i ∈ b, u i) + peak u l := by
  apply peak_shift
  intro x
  unfold levels
  rw [cons_levels,shift,zero_add,base u l (∑ i ∈ b, u i)]
  constructor
  · intro hx
    rcases List.mem_cons.mp hx with h0|h1
    · subst x
      rw [show 0-(∑ i ∈ b, u i) = total u l by linarith]
      exact sum_mem_levels u l
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp h1
      rw [← he,add_sub_cancel_left]
      exact ha
  · intro hx
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hx,by ring⟩)

theorem peak_append_closed (u : ι → ℝ) (b : Finset ι) (l : List (Finset ι))
    (h : (∑ i ∈ b, u i) + total u l = 0) :
    peak u (l++[b]) = peak u l := by
  apply peak_eq_of_mem
  intro x
  unfold levels
  rw [finish,zero_add,show total u l + (∑ i ∈ b, u i) = 0 by linarith]
  constructor
  · intro hx
    rcases List.mem_append.mp hx with h0|h1
    · exact h0
    · have h0 : x = 0 := List.mem_singleton.mp h1
      subst x
      exact zero_mem_levels u l
  · exact List.mem_append_left _

def spread (u : ι → ℝ) (l : List (Finset ι)) : ℝ := peak u l + peak (-u) l

theorem spread_cons_closed (u : ι → ℝ) (b : Finset ι) (l : List (Finset ι))
    (h : (∑ i ∈ b, u i) + total u l = 0) :
    spread u (b::l) = spread u l := by
  have hn : (∑ i ∈ b, (-u) i) + total (-u) l = 0 := by
    simp only [Pi.neg_apply,Finset.sum_neg_distrib,total_neg]
    linarith
  rw [spread,spread,peak_cons_closed u b l h,peak_cons_closed (-u) b l hn]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib]
  ring

theorem spread_append_closed (u : ι → ℝ) (b : Finset ι) (l : List (Finset ι))
    (h : (∑ i ∈ b, u i) + total u l = 0) :
    spread u (l++[b]) = spread u l := by
  have hn : (∑ i ∈ b, (-u) i) + total (-u) l = 0 := by
    simp only [Pi.neg_apply,Finset.sum_neg_distrib,total_neg]
    linarith
  rw [spread,spread,peak_append_closed u b l h,peak_append_closed (-u) b l hn]

theorem levels_reverse (u : ι → ℝ) (l : List (Finset ι)) (p : ℝ) :
    levels u p l.reverse = (levels (-u) (p+total u l) l).reverse := by
  induction l generalizing p with
  | nil => simp [levels,Continuum.MarkedPartitions.levels,total]
  | cons b l ih =>
    unfold levels at *
    rw [List.reverse_cons,finish,List.map_reverse,List.sum_reverse,cons_levels,shift,
      List.reverse_cons,ih p]
    congr 1
    · congr 1
      simp only [total,List.map_cons,List.sum_cons,Pi.neg_apply,Finset.sum_neg_distrib]
      abel_nf
    · simp only [total,List.map_cons,List.sum_cons]
      abel_nf

theorem peak_reverse_closed (u : ι → ℝ) (l : List (Finset ι)) (h : total u l = 0) :
    peak u l.reverse = peak (-u) l := by
  apply peak_eq_of_mem
  intro x
  rw [levels_reverse,h,zero_add,List.mem_reverse]

#print axioms peak_reverse_closed

end Lattice.ColdCumulant
