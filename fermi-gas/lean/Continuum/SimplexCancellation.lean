module

public import Continuum.OrbitAverage
public import Continuum.OrderedPeak

/-!
# All-order cancellation for the ordered-simplex integral

At each composition, take the maximum over block endpoints, sum over
the permutations of the ordered sample, and integrate in the strict
ordering cone. Averaging over the frequency permutations and both
signs gives zero above order two. This is a finite-dimensional identity,
independent of any assertion about a random matrix limit.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.OrderedBlocks Continuum.BlockRotation Continuum.BlockOrders
open Continuum.CyclicMinimum Continuum.ListMinimum Continuum.OrbitAverage
namespace Continuum.SimplexCancellation

def peaks (n : ℕ) (v : List ℝ) : ℝ :=
  if h : 0 < v.length ∧ v.length ≤ n then
    letI : NeZero v.length := ⟨h.1.ne'⟩
    OrderedPeak.integral h.2 v.get
  else 0

theorem evaluate (n : ℕ) (v : List ℝ) (p : 0 < v.length) (q : v.length ≤ n) :
    peaks n v = coupled (List.replicate v.length 0) - coupled v := by
  have : NeZero v.length := ⟨p.ne'⟩
  rw [peaks,dite_eq_left ⟨p,q⟩,OrderedPeak.evaluate,List.ofFn_get]

variable {ι : Type*} (l : List (Finset ι))

theorem number (u : ι → ℝ) : (endpoints u l).length = l.length := by
  simp [endpoints,MarkedPartitions.levels]

theorem zero_levels : endpoints (0 : ι → ℝ) l = List.replicate l.length 0 := by
  have e : MarkedPartitions.levels (0 : ι → ℝ) 0 l = List.replicate (l.length+1) 0 := by
    induction l with
    | nil => simp [MarkedPartitions.levels]
    | cons b l ih =>
      rw [cons_levels,shift]
      simp only [Pi.zero_apply,Finset.sum_const_zero,add_zero,ih,List.length_cons]
      exact (List.replicate_succ (n := l.length+1) (a := (0:ℝ))).symm
  rw [endpoints,e,List.replicate_succ,List.tail_cons]

theorem size_limit {m : List ℕ} (p : ∀ i ∈ m, 0 < i) : m.length ≤ m.sum := by
  induction m with
  | nil => simp
  | cons i m ih =>
    rw [List.forall_mem_cons] at p
    rw [List.length_cons,List.sum_cons]
    have t := ih p.2
    omega

variable [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)

theorem at_partition (a : l ∈ partitions s) (p : 0 < s.card) :
    peaks s.card (endpoints u l) =
      coupled (endpoints (0 : ι → ℝ) l) - coupled (endpoints u l) := by
  have t := comp_iff.mp (show sizes l ∈ compositions s from Finset.mem_image_of_mem _ a)
  have e := size_limit t.1
  rw [t.2,sizes,List.length_map] at e
  have q : 0 < l.length := by
    by_contra! w
    have v : l = [] := List.length_eq_zero_iff.mp (by omega)
    have h := t.2
    rw [v,sizes,List.map_nil,List.sum_nil] at h
    omega
  rw [evaluate _ _ (by rwa [number]) (by rwa [number]),number,zero_levels]

/-- The average of the two signs is represented by their sum, without
the factor one half, matching the factor two in the cumulant formula. -/
def response (s : Finset ι) (u : ι → ℝ) :=
  average s (fun l => peaks s.card (endpoints u l))

theorem reduction (p : 0 < s.card) :
    response s u = kernel s 0 - kernel s u := by
  rw [response,grouped,kernel,kernel,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [at_partition l s u a p,term,term,mul_sub,sub_div]

theorem higher (n : 3 ≤ s.card) (h : ∑ j ∈ s, u j = 0) :
    response s u = 0 := by
  rw [reduction s u (by omega),cancel u s h n,cancel 0 s (by simp) n,sub_zero]

end Continuum.SimplexCancellation
