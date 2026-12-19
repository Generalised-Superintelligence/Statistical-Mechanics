module

public import Continuum.EdgeCancellation

/-!
# Ordered disjoint blocks with the marked block suppressed

The final block consists of the mark together with all unused labels.
There is no quotient by permutations of equal frequencies. Labels are
retained even at equal or zero arguments.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.OrderedBlocks
namespace Continuum.MarkedPartitions

variable {ι : Type*} [DecidableEq ι] (s : Finset ι)

def chains (s : Finset ι) : Finset (List (Finset ι)) :=
  insert [] ((parts s).attach.biUnion fun b =>
    (chains (s\b.1)).image (List.cons b.1))
termination_by s.card
decreasing_by exact Finset.card_lt_card (smaller s b.2)

theorem unfold_chains : chains s =
    insert [] ((parts s).biUnion fun b => (chains (s\b)).image (List.cons b)) := by
  rw [chains]
  ext l
  simp [Finset.mem_biUnion]

theorem nil : [] ∈ chains s := by rw [unfold_chains]; exact Finset.mem_insert_self _ _

theorem cons (b : Finset ι) (l : List (Finset ι)) :
    b :: l ∈ chains s ↔ b ∈ parts s ∧ l ∈ chains (s\b) := by
  rw [unfold_chains]
  simp [Finset.mem_biUnion, and_assoc, and_comm]

theorem membership (l : List (Finset ι)) :
    l ∈ chains s ↔ l.Pairwise Disjoint ∧ ∀ b ∈ l, b.Nonempty ∧ b ⊆ s := by
  induction l generalizing s with
  | nil => simp [nil]
  | cons b l ih =>
    rw [cons,ih,List.pairwise_cons, List.forall_mem_cons,parts,Finset.mem_erase,
      Finset.mem_powerset,← Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨k,t,q⟩
      refine ⟨⟨fun c h => ?_,t⟩, k, fun c h => ⟨(q c h).1,
        fun _ x => (Finset.mem_sdiff.mp ((q c h).2 x)).1⟩⟩
      exact Finset.disjoint_left.mpr fun _ y z =>
        (Finset.mem_sdiff.mp ((q c h).2 z)).2 y
    rintro ⟨⟨v,t⟩,k,q⟩
    exact ⟨k,t,fun c h => ⟨(q c h).1,fun _ z => Finset.mem_sdiff.mpr
      ⟨(q c h).2 z,fun y => Finset.disjoint_left.mp (v c h) y z⟩⟩⟩

theorem split_sum {M : Type*} [AddCommMonoid M] (g : List (Finset ι) → M) :
    ∑ l ∈ chains s, g l = g [] + ∑ b ∈ parts s, ∑ l ∈ chains (s\b), g (b :: l) := by
  rw [unfold_chains,Finset.sum_insert (by simp), Finset.sum_biUnion]
  · congr 1
    exact Finset.sum_congr rfl fun b _ =>
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  intro a _ b _ h
  refine Finset.disjoint_left.mpr fun l ha hb => ?_
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,_,e⟩ := Finset.mem_image.mp hb
  exact h (List.cons.inj e).1.symm

def sign (l : List (Finset ι)) : ℝ := (-1)^l.length

omit [DecidableEq ι] in
theorem sign_cons (b : Finset ι) (l : List (Finset ι)) :
    sign (b :: l) = -sign l := by simp [sign,pow_succ]

theorem signed_count :
    ∑ l ∈ chains s, sign l = if s = ∅ then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [split_sum]
    simp_rw [sign_cons,Finset.sum_neg_distrib]
    have e : ∑ b ∈ parts s, ∑ l ∈ chains (s\b), sign l =
        ∑ b ∈ parts s, if b = s then (1:ℝ) else 0 := by
      refine Finset.sum_congr rfl fun b h => ?_
      rw [ih (s\b) (smaller s h)]
      have r := Finset.mem_powerset.mp (Finset.mem_erase.mp h).2
      simp only [Finset.sdiff_eq_empty_iff_subset,
        show s ⊆ b ↔ b = s from ⟨fun x => Finset.Subset.antisymm r x,fun y => y ▸ le_rfl⟩]
    rw [e,Finset.sum_ite_eq']
    by_cases h : s = ∅ <;> simp [sign,parts,h]

variable (u : ι → ℝ)

/-- The common base followed by the partial sums at the block endpoints. -/
def levels (u : ι → ℝ) (p : ℝ) (l : List (Finset ι)) :=
  l.scanl (fun x b => shift u b x) p

def weight (u : ι → ℝ) (p : ℝ) (l : List (Finset ι)) :=
  ((levels u p l).map occupation).prod

omit [DecidableEq ι] in
theorem weight_empty (p : ℝ) : weight u p [] = occupation p := by
  simp [weight,levels]

omit [DecidableEq ι] in
theorem weight_cons (p : ℝ) (b : Finset ι) (l : List (Finset ι)) :
    weight u p (b :: l) = occupation p * weight u (shift u b p) l := by
  simp [weight,levels,List.scanl_cons]

theorem signed_product (p : ℝ) :
    ∑ l ∈ chains s, sign l * weight u p l = response u s p := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rw [split_sum,weight_empty,expand, mul_sub,mul_one,Finset.mul_sum]
    simp only [sign_cons,weight_cons,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
    congr 1
    · simp [sign]
    exact Finset.sum_congr rfl fun b h => by
      rw [← ih _ (smaller s h),Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem signed_difference (p : ℝ) (h : s.Nonempty) :
    ∑ l ∈ chains s, sign l * (weight u p l - occupation p) = response u s p := by
  simp_rw [mul_sub,Finset.sum_sub_distrib,signed_product,← Finset.sum_mul,
    signed_count,ite_eq_right h.ne_empty,zero_mul,sub_zero]

end Continuum.MarkedPartitions
