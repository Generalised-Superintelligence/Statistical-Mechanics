module

public import Continuum.SimplexCancellation

/-!
# From labeled frequencies to the six sign vectors

The deterministic list of frequencies is cut after each part of a
composition. The sums below count all permutations with multiplicity,
also for repeated entries.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.OrderedBlocks Continuum.BlockRotation Continuum.BlockOrders
open Continuum.CyclicMinimum Continuum.OrbitAverage Continuum.SimplexCancellation
namespace Continuum.FrequencyLists

def partials : List ℕ → List ℝ → ℝ → List ℝ
  | [], _, _ => []
  | n :: m, w, p =>
    let q := p+(w.take n).sum
    q :: partials m (w.drop n) q

variable {ι : Type*} [DecidableEq ι] (u : ι → ℝ)

theorem cut_sums (m : List ℕ) {w : List ι} (h : w.Nodup) (p : ℝ) :
    MarkedPartitions.levels u p (cutAt m w) = p :: partials m (w.map u) p := by
  induction m generalizing w p with
  | nil => simp [cutAt,MarkedPartitions.levels,partials]
  | cons n m ih =>
    obtain ⟨a,b,_⟩ := cut_split h n
    rw [cutAt,cons_levels,ih b,shift,List.sum_toFinset u a,List.map_take,List.map_drop,partials]

theorem orders_eq {w : List ι} (h : w.Nodup) :
    orders w.toFinset = w.permutations.toFinset := by
  ext x
  rw [order_iff,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨q,e⟩
    rw [List.perm_ext_iff_of_nodup q h]
    exact fun i => by rw [← List.mem_toFinset, e, List.mem_toFinset]
  intro e
  exact ⟨h.perm e.symm,by ext; simp [e.mem_iff]⟩

def profile (s : Finset ι) (v : List ℝ) :=
  ∑ m ∈ compositions s, coefficient s.card m * peaks s.card (partials m v 0)

theorem formula {w : List ι} (h : w.Nodup) :
    SimplexCancellation.response w.toFinset u =
      (((w.map u).permutations.map (profile w.toFinset)).sum / (w.length.factorial:ℝ)) := by
  have q (x : List ι) (hx : x ∈ orders w.toFinset) :
      (∑ m ∈ compositions w.toFinset, coefficient w.toFinset.card m *
        peaks w.toFinset.card (endpoints u (cutAt m x))) =
        profile w.toFinset (x.map u) := by
    simp only [profile,endpoints,cut_sums u _ (order_iff.mp hx).1, List.tail_cons]
  rw [SimplexCancellation.response,OrbitAverage.average,Finset.sum_congr rfl q,orders_eq h,
    List.sum_toFinset _ (List.nodup_permutations _ h), List.toFinset_card_of_nodup h,
    ← List.map_permutations,List.map_map]
  rfl

theorem permutation_cancel {w : List ι} (h : w.Nodup) (n : 3 ≤ w.length)
    (q : (w.map u).sum = 0) :
    ((w.map u).permutations.map (profile w.toFinset)).sum = 0 := by
  have a := SimplexCancellation.higher w.toFinset u
    (by rwa [List.toFinset_card_of_nodup h]) (by rwa [List.sum_toFinset u h])
  rw [formula u h,div_eq_zero_iff] at a
  exact a.resolve_right (by exact_mod_cast (Nat.factorial_pos w.length).ne')

theorem four (f : List ℝ → ℝ) (a b : ℝ) :
    (([a,a,b,b].permutations.map f).sum) = 4 *
      (f [a,a,b,b] + f [a,b,a,b] + f [a,b,b,a] + f [b,a,a,b] + f [b,a,b,a] + f [b,b,a,a]) := by
  rw [((List.permutations_perm_permutations' [a,a,b,b]).map f).sum_eq]
  simp [List.permutations',List.permutations'Aux]
  ring

def signs (x : ℝ) (i : ℕ) := if i < 2 then x else -x

def fourLabels : Finset ℕ := {0,1,2,3}

theorem six (x : ℝ) :
    profile fourLabels [x,x,-x,-x] + profile fourLabels [x,-x,x,-x] +
    profile fourLabels [x,-x,-x,x] + profile fourLabels [-x,x,x,-x] +
    profile fourLabels [-x,x,-x,x] + profile fourLabels [-x,-x,x,x] = 0 := by
  have e : [0,1,2,3].map (signs x) = [x,x,-x,-x] := by norm_num [signs]
  have t := permutation_cancel (signs x) (w := [0,1,2,3]) (by decide) (by decide)
    (by rw [e]; simp)
  rw [e,show ([0,1,2,3] : List ℕ).toFinset = fourLabels by decide,four] at t
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

end Continuum.FrequencyLists
