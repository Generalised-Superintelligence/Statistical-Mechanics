module

public import Continuum.LogisticThreshold

/-!
# Signed sums of ordered blocks at a Fermi edge

One label is marked and belongs to the last block. The remaining
labels form a finite set. Either they all join the mark, or a nonempty
first block is chosen and the base frequency is shifted by its sum.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
namespace Continuum.OrderedBlocks

variable {ι : Type*} [DecidableEq ι] (u : ι → ℝ) (s : Finset ι) (p : ℝ)

def occupation (x : ℝ) := (1+exp x)⁻¹

def shift (u : ι → ℝ) (s : Finset ι) (p : ℝ) := p + ∑ i ∈ s, u i

def parts (s : Finset ι) := s.powerset.erase ∅

theorem smaller {b : Finset ι} (h : b ∈ parts s) : s \ b ⊂ s := by
  obtain ⟨n,a⟩ := Finset.mem_erase.mp h
  obtain ⟨x,l⟩ := Finset.nonempty_iff_ne_empty.mpr n
  exact ⟨Finset.sdiff_subset,fun e => (Finset.mem_sdiff.mp
    (e (Finset.mem_powerset.mp a l))).2 l⟩

def response (u : ι → ℝ) (s : Finset ι) (p : ℝ) : ℝ :=
  occupation p * (1 - ∑ b ∈ (parts s).attach,
    response u (s \ b.1) (shift u b.1 p))
termination_by s.card
decreasing_by exact Finset.card_lt_card (smaller s b.2)

theorem expand :
    response u s p = occupation p * (1-∑ b ∈ parts s, response u (s\b) (shift u b p)) := by
  rw [response,← Finset.sum_attach (parts s) (fun b => response u (s\b) (shift u b p))]

theorem empty : response u ∅ p = occupation p := by
  rw [expand]
  simp [parts]

theorem sum (f : Finset ι → ℝ) :
    ∑ b ∈ s.powerset, f b = ∑ b ∈ parts s, f b + f ∅ :=
  (Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.empty_subset s))).symm

theorem linear :
    exp p * response u s p + ∑ b ∈ s.powerset, response u (s\b) (shift u b p) = 1 := by
  rw [sum,Finset.sdiff_empty,shift,Finset.sum_empty,add_zero,expand u s p,occupation]
  have e : 1+exp p ≠ 0 := by positivity
  unfold shift
  field_simp
  ring

theorem insert_sum {i : ι} (h : i ∉ s) :
    exp p * response u (insert i s) p +
      ∑ b ∈ s.powerset, response u (insert i (s\b)) (shift u b p) =
    exp (p+u i) * response u s (p+u i) := by
  have e := linear u (insert i s) p
  rw [Finset.sum_powerset_insert h] at e
  have a (b : Finset ι) (q : b ∈ s.powerset) : i ∉ b :=
    fun v => h (Finset.mem_powerset.mp q v)
  have j : ∑ b ∈ s.powerset, response u (insert i s \ b) (shift u b p) =
      ∑ b ∈ s.powerset, response u (insert i (s\b)) (shift u b p) := by
    exact Finset.sum_congr rfl fun b q => by rw [Finset.insert_sdiff_of_notMem _ (a b q)]
  have k : ∑ b ∈ s.powerset, response u (insert i s \ insert i b) (shift u (insert i b) p) =
      ∑ b ∈ s.powerset, response u (s\b) (shift u b (p+u i)) := by
    refine Finset.sum_congr rfl fun b q => ?_
    rw [Finset.insert_sdiff_insert,Finset.sdiff_insert,
      Finset.erase_eq_of_notMem (show i ∉ s\b from fun g => h (Finset.mem_sdiff.mp g).1),
      shift,Finset.sum_insert (a b q),← add_assoc,shift]
  rw [j,k] at e
  linarith only [e,linear u s (p+u i)]

def factor (t : ℝ) := 1-exp (-t)

theorem factor_ne {t : ℝ} (p : t ≠ 0) : factor t ≠ 0 := by
  rw [factor,sub_ne_zero,ne_comm,Ne,exp_eq_one_iff,neg_eq_zero]
  exact p

theorem shift_exp (t p : ℝ) :
    factor t * exp (p+t) = exp (p+t)-exp p := by
  rw [factor,sub_mul,one_mul,← exp_add,show -t+(p+t) = p by ring]

theorem difference {i : ι} (h : i ∉ s) :
    factor (u i) * response u (insert i s) p =
      response u s p - response u s (p+u i) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    have e := insert_sum u s p h
    have v := linear u s p
    have w := linear u s (p+u i)
    have l : factor (u i) * (∑ b ∈ parts s,
        response u (insert i (s\b)) (shift u b p)) =
        (∑ b ∈ parts s, response u (s\b) (shift u b p)) -
        ∑ b ∈ parts s, response u (s\b) (shift u b (p+u i)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b a => ?_
      have n : i ∉ s\b := fun g => h (Finset.mem_sdiff.mp g).1
      rw [ih (s\b) (smaller s a) (shift u b p) n]
      unfold shift
      rw [add_right_comm]
    have z : shift u ∅ p = p := by simp [shift]
    rw [sum,Finset.sdiff_empty,z] at e v
    rw [sum,Finset.sdiff_empty,show shift u ∅ (p+u i) = p+u i by simp [shift]] at w
    apply mul_left_cancel₀ (show exp p + 1 ≠ 0 by positivity)
    linear_combination factor (u i) * e - v + w - l +
      response u s (p+u i) * shift_exp (u i) p

end Continuum.OrderedBlocks
