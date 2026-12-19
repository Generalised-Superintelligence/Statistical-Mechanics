module

public import Continuum.BlockOrders
public import Continuum.CyclicMinimum

/-!
# The sum over compositions and permutations

The factorial in the cumulant coefficient counts orderings of
labeled frequencies. Its denominator is exactly the cardinality of
each fiber under the cut map.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Continuum.MarkedPartitions Continuum.BlockRotation Continuum.BlockOrders
open Continuum.CyclicMinimum Continuum.ListMinimum
namespace Continuum.OrbitAverage

variable {ι : Type*} [DecidableEq ι] (s : Finset ι)

theorem group (m : List ℕ) (p : m ∈ compositions s) (f : List (Finset ι) → ℝ) :
    ∑ w ∈ orders s, f (cutAt m w) =
    ∑ l ∈ (partitions s).filter (fun l => sizes l = m), (ways m : ℝ) * f l := by
  have a (w : List ι) (h : w ∈ orders s) :
      cutAt m w ∈ (partitions s).filter (fun l => sizes l = m) := by
    have q := comp_iff.mp p
    obtain ⟨k,e,_⟩ := cut_valid (order_iff.mp h).1 q.1 (q.2.trans (length h).symm)
    rw [(order_iff.mp h).2] at k
    exact Finset.mem_filter.mpr ⟨k,e⟩
  rw [← Finset.sum_fiberwise_of_maps_to' a f]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨k,rfl⟩ := Finset.mem_filter.mp hl
  rw [fiber k,Finset.sum_const,BlockOrders.multiplicity,nsmul_eq_mul]

def coefficient (n : ℕ) (m : List ℕ) : ℝ :=
  (-1:ℝ)^(m.length+1) / m.length * ((n.factorial : ℝ) / ways m)

def average (s : Finset ι) (f : List (Finset ι) → ℝ) :=
  (∑ w ∈ orders s, ∑ m ∈ compositions s,
    coefficient s.card m * f (cutAt m w)) / (s.card.factorial : ℝ)

theorem grouped (f : List (Finset ι) → ℝ) :
    average s f = ∑ l ∈ partitions s, (-sign l * f l) / l.length := by
  have k (l : List (Finset ι)) (h : l ∈ partitions s) :
      sizes l ∈ compositions s := Finset.mem_image_of_mem _ h
  rw [average,Finset.sum_comm,Finset.sum_div,← Finset.sum_fiberwise_of_maps_to k]
  refine Finset.sum_congr rfl fun m p => ?_
  rw [← Finset.mul_sum,group s m p, Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun l h => ?_
  obtain ⟨a,rfl⟩ := Finset.mem_filter.mp h
  have w : (ways (sizes l) : ℝ) ≠ 0 := by exact_mod_cast (ways_pos _).ne'
  have v : (s.card.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have e : (sizes l).length = l.length := by simp [sizes]
  rw [coefficient,e,pow_succ,sign]
  field_simp

/-- Twice the symmetrized kernel, with both signs of the frequencies. -/
def cumulant (u : ι → ℝ) :=
  average s (fun l => coupled (endpoints u l))

theorem match_kernel (u : ι → ℝ) :
    cumulant s u = kernel s u :=
  grouped s (fun l => coupled (endpoints u l))

theorem higher (u : ι → ℝ) (h : ∑ i ∈ s, u i = 0) (n : 3 ≤ s.card) :
    cumulant s u = 0 := by
  rw [match_kernel,cancel u s h n]

end Continuum.OrbitAverage
