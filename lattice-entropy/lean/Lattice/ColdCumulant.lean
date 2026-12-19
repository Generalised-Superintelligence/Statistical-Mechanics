module

public import Lattice.ColdCumulantLimit
public import Lattice.ColdCumulantRotation

/-! Exact combinatorial cancellation of closed zero-temperature cumulants. -/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Finset
open Continuum.BlockRotation
open Continuum.MarkedPartitions
namespace Lattice.ColdCumulant

variable {ι : Type*} [DecidableEq ι]

def coefficient (l : List (Finset ι)) : ℝ := -sign l / (l.length:ℝ)

theorem coefficient_cancel (s : Finset ι) (hs : 2 ≤ s.card) :
    ∑ l ∈ partitions s, coefficient l = 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hne : (s.erase i).Nonempty := by
    rw [←Finset.card_pos,Finset.card_erase_of_mem hi]
    omega
  rw [show (∑ l ∈ partitions s, coefficient l) = ∑ l ∈ partitions s, (-sign l) / l.length by rfl,
    cut s i hi (fun l => -sign l) (fun l _ => by simp [sign])]
  simp only [complete,sign_cons,neg_neg,signed_count,ite_eq_right hne.ne_empty]

def term (u : ι → ℝ) (l : List (Finset ι)) := -sign l * spread u l

theorem term_rotate (s : Finset ι) (u : ι → ℝ)
    (h : ∑ i ∈ s, u i = 0) {l : List (Finset ι)} (hl : l ∈ partitions s) :
    term u (l.rotate 1) = term u l := by
  cases l with
  | nil => simp
  | cons b l =>
    have eq := Continuum.CyclicMinimum.total_weight u (b::l) s hl
    have cl : (∑ i ∈ b, u i) + total u l = 0 := by simpa only [total,List.map_cons,List.sum_cons,h] using eq
    have signs : sign ((b::l).rotate 1) = sign (b::l) := by simp [sign]
    rw [term,term,signs,show (b::l).rotate 1 = l++[b] by simp [List.rotate_cons_succ],
      spread_append_closed u b l cl,spread_cons_closed u b l cl]

theorem spread_cancel (s : Finset ι) (u : ι → ℝ)
    (h : ∑ i ∈ s, u i = 0) (hs : 3 ≤ s.card) :
    ∑ l ∈ partitions s, coefficient l * spread u l = 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hcard : 2 ≤ (s.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  have eq : (∑ l ∈ partitions s, coefficient l * spread u l) =
      ∑ l ∈ partitions s, term u l / l.length := by
    apply Finset.sum_congr rfl
    intro l _
    unfold coefficient term
    ring
  rw [eq,cut s i hi (term u) (fun l hl => term_rotate s u h hl)]
  have eq' : (∑ l ∈ chains (s.erase i), term u (complete s l)) =
      ∑ l ∈ chains (s.erase i), sign l * spread u l := by
    apply Finset.sum_congr rfl
    intro l hl
    have hm := (marked_head s i hi hl).1
    have cl := Continuum.CyclicMinimum.total_weight u (complete s l) s hm
    rw [complete,List.map_cons,List.sum_cons,h] at cl
    rw [term,complete,sign_cons,neg_neg,spread_cons_closed u _ l cl]
  rw [eq']
  simp only [spread,mul_add,Finset.sum_add_distrib,signed_chain_peak _ _ hcard,add_zero]

theorem peak_sum_reverse (s : Finset ι) (u : ι → ℝ)
    (h : ∑ i ∈ s, u i = 0) :
    ∑ l ∈ partitions s, coefficient l * peak (-u) l =
      ∑ l ∈ partitions s, coefficient l * peak u l := by
  apply Finset.sum_bijective List.reverse
    (show Function.Bijective (List.reverse : List (Finset ι) → List (Finset ι)) from
      (show Function.Involutive (List.reverse : List (Finset ι) → List (Finset ι)) from List.reverse_reverse).bijective)
  · intro l
    exact ⟨fun hl => perm s hl l.reverse_perm.symm,fun hl => perm s hl l.reverse_perm⟩
  · intro l hl
    have cl := Continuum.CyclicMinimum.total_weight u l s hl
    rw [h] at cl
    simp only [coefficient,sign,List.length_reverse,peak_reverse_closed u l cl]

/-- The one-sided extremum contribution to every closed cumulant of order
at least three cancels, including coincident and vanishing displacements. -/
theorem cancel (s : Finset ι) (u : ι → ℝ)
    (h : ∑ i ∈ s, u i = 0) (hs : 3 ≤ s.card) :
    ∑ l ∈ partitions s, coefficient l * peak u l = 0 := by
  have e := spread_cancel s u h hs
  rw [show (∑ l ∈ partitions s, coefficient l * spread u l) =
    (∑ l ∈ partitions s, coefficient l * peak u l) +
    (∑ l ∈ partitions s, coefficient l * peak (-u) l) by simp [spread,mul_add,Finset.sum_add_distrib],
    peak_sum_reverse s u h] at e
  linarith

#print axioms coefficient_cancel
#print axioms cancel

end Lattice.ColdCumulant
