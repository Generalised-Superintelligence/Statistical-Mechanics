module

public import Continuum.BlockRotation
public import Continuum.ListMinimum

/-!
# The cyclic sum over ordered set partitions

Only the total-frequency constraint enters the rotation law. The two
signs of the frequency vector remove the affine term of the minimum.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.OrderedBlocks Continuum.LogisticLaw Continuum.BlockRotation
open Continuum.MarkedMinimum Continuum.MarkedPartitions Continuum.ListMinimum
namespace Continuum.CyclicMinimum

variable {ι : Type*} (u : ι → ℝ) (l : List (Finset ι))

/-- Ordered partial sums at the block endpoints. -/
def endpoints := (levels u 0 l).tail

theorem base (p : ℝ) :
    levels u p l = (levels u 0 l).map (fun t => p+t) := by
  rw [levels_eq,levels_eq,List.map_ofFn]
  simp [Function.comp_def]

theorem zero : levels u 0 l = 0 :: endpoints u l := by
  cases l <;> simp [endpoints,levels]

theorem cons_levels (b : Finset ι) (p : ℝ) :
    levels u p (b :: l) = p :: levels u (shift u b p) l := by
  simp only [levels,List.scanl_cons]

theorem start (b : Finset ι) :
    endpoints u (b :: l) = (levels u 0 l).map (fun t => (∑ i ∈ b, u i)+t) := by
  rw [endpoints,cons_levels,List.tail_cons,base,shift,zero_add]

theorem opening (b : Finset ι) :
    coupled (endpoints u (b :: l)) = coupled (levels u 0 l) := by
  rw [start,translate (by rw [zero]; simp)]

theorem finish (b : Finset ι) (p : ℝ) :
    levels u p (l ++ [b]) =
      levels u p l ++ [p+(l.map fun c => ∑ j ∈ c, u j).sum + ∑ j ∈ b, u j] := by
  induction l generalizing p with
  | nil => simp [levels,shift]
  | cons c l ih =>
    simp only [List.cons_append, List.map_cons, List.sum_cons]
    rw [cons_levels,cons_levels,List.cons_append,ih,shift]
    simp only [add_assoc]

theorem walk_neg (p : ℝ) :
    levels (-u) (-p) l = (levels u p l).map Neg.neg := by
  induction l generalizing p with
  | nil => simp [levels]
  | cons b l ih =>
    have a : shift (-u) b (-p) = -(shift u b p) := by
      simp [shift,Finset.sum_neg_distrib,add_comm]
    rw [cons_levels,cons_levels,a,ih,List.map_cons]

theorem signed (l : List (Finset ι)) :
    coupled (levels u 0 l) =
      (value u l - ∫ x, x ∂law) + (value (-u) l - ∫ x, x ∂law) := by
  have a (v : ι → ℝ) : bare (levels v 0 l) = value v l - ∫ x, x ∂law := by
    rw [levels_eq]
    simpa only [zero_add,MarkedMinimum.value] using mean (vertex v l)
  rw [coupled,← walk_neg,neg_zero,a,a]

variable [DecidableEq ι] (s : Finset ι)

theorem total_weight (hl : l ∈ partitions s) :
    (l.map fun b => ∑ j ∈ b, u j).sum = ∑ j ∈ s, u j := by
  obtain ⟨a,b,c⟩ := (member s l).mp hl
  have w := (Finset.mem_filter.mp hl).2
  rw [← w]
  clear w hl b c
  induction l with
  | nil => simp [used]
  | cons b l ih =>
    rw [List.pairwise_cons] at a
    have e : used (b :: l) = b ∪ used l := by
      ext j
      simp [used_iff]
    have k : Disjoint b (used l) := by
      refine Finset.disjoint_left.mpr fun j h q => ?_
      obtain ⟨c,g,v⟩ := used_iff.mp q
      exact Finset.disjoint_left.mp (a.1 c g) h v
    rw [List.map_cons,List.sum_cons,ih a.2,e,Finset.sum_union k]

def term (u : ι → ℝ) (l : List (Finset ι)) :=
  -sign l * coupled (endpoints u l)

def kernel (s : Finset ι) (u : ι → ℝ) :=
  ∑ l ∈ partitions s, term u l / l.length

theorem close (h : ∑ i ∈ s, u i = 0) {b : Finset ι}
    (hl : b :: l ∈ partitions s) :
    endpoints u (l ++ [b]) = endpoints u l ++ [0] := by
  have e := total_weight u (b :: l) s hl
  rw [List.map_cons,List.sum_cons,h,add_comm] at e
  unfold endpoints
  rw [finish,zero_add,e,zero]
  rfl

theorem rotate (h : ∑ i ∈ s, u i = 0) (hl : l ∈ partitions s) :
    term u (l.rotate 1) = term u l := by
  cases l with
  | nil => simp
  | cons b l =>
    have w : sign ((b :: l).rotate 1) = sign (b :: l) := by simp [sign]
    rw [term,term,w,show (b :: l).rotate 1 = l ++ [b] by simp [List.rotate_cons_succ],
      close u l s h hl,ListMinimum.perm (List.perm_append_singleton _ _),opening,zero]

theorem decomposition (h : ∑ j ∈ s, u j = 0) (n : 2 ≤ s.card) (i : ι) (q : i ∈ s) :
    kernel s u = total (s.erase i) u + total (s.erase i) (-u) := by
  have ne : (s.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem q]
    omega
  rw [kernel,cut s i q (term u) (fun l => rotate u l s h)]
  simp only [term,complete,sign_cons,neg_neg,opening,signed,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.sum_mul,
    signed_count,ite_eq_right ne.ne_empty,zero_mul,sub_zero,total]

theorem cancel (h : ∑ j ∈ s, u j = 0) (n : 3 ≤ s.card) :
    kernel s u = 0 := by
  obtain ⟨i,q⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have a : 2 ≤ (s.erase i).card := by rw [Finset.card_erase_of_mem q]; omega
  rw [decomposition u s h (by omega) i q,higher _ _ a,higher _ _ a,add_zero]

end Continuum.CyclicMinimum
