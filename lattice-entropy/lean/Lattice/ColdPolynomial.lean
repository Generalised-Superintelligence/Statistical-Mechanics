module

public import Continuum.BlockRotation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernoulli cumulant polynomials from the labelled block sum

Cutting the cyclic ordered partitions at a marked label gives the
chain polynomial. The recursion for chains under insertion of one
label is exactly polynomial differentiation of the cumulant.
-/

@[expose] public section
noncomputable section
open scoped Polynomial Classical
open Polynomial
open Continuum.MarkedPartitions Continuum.OrderedBlocks Continuum.BlockRotation
namespace Lattice.ColdPolynomial

variable {ι : Type*} [DecidableEq ι]

def cumulant (s : Finset ι) : ℝ[X] :=
  ∑ l ∈ partitions s, C (-sign l / (l.length:ℝ)) * X^l.length

def chainPolynomial (s : Finset ι) : ℝ[X] :=
  ∑ l ∈ chains s, C (sign l) * X^l.length

theorem chain_expand (s : Finset ι) :
    chainPolynomial s = 1-X*(∑ b ∈ parts s, chainPolynomial (s\b)) := by
  rw [chainPolynomial,split_sum]
  have cons_eq (b : Finset ι) (l : List (Finset ι)) :
      C (sign (b::l)) * X^(b::l).length = -(X*(C (sign l)*X^l.length)) := by
    rw [sign_cons,List.length_cons,map_neg,pow_succ]
    ring
  simp_rw [cons_eq,Finset.sum_neg_distrib,← Finset.mul_sum]
  rw [← sub_eq_add_neg]
  change C (sign ([] : List (Finset ι))) * X^0 -
      X*(∑ b ∈ parts s, chainPolynomial (s\b)) = _
  simp [sign]

theorem chain_empty : chainPolynomial (∅ : Finset ι) = 1 := by
  rw [chain_expand]
  simp [parts]

theorem sum_parts (s : Finset ι) (f : Finset ι → ℝ[X]) :
    (∑ b ∈ s.powerset, f b) = (∑ b ∈ parts s, f b) + f ∅ :=
  (Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.empty_subset s))).symm

theorem chain_linear (s : Finset ι) :
    (1-X)*chainPolynomial s + X*(∑ b ∈ s.powerset, chainPolynomial (s\b)) = 1 := by
  rw [sum_parts,Finset.sdiff_empty]
  linear_combination chain_expand s

/-- The insertion identity for chains, including the absent new label.
It is proved by splitting the powerset at the new label and inducting
over proper subsets. -/
theorem chain_insert (s : Finset ι) {i : ι} (hi : i ∉ s) :
    chainPolynomial (insert i s) =
      (1-X)*(chainPolynomial s+X*(derivative (chainPolynomial s))) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let F := chainPolynomial s
    let R := ∑ b ∈ parts s, chainPolynomial (s\b)
    have recF : F = 1-X*R := chain_expand s
    have derivF : derivative F = -R-X*(derivative R) := by
      rw [recF,derivative_sub,derivative_one,derivative_mul,derivative_X,one_mul]
      ring
    have h := chain_linear (insert i s)
    rw [Finset.sum_powerset_insert hi] at h
    have absent (b : Finset ι) (hb : b ∈ s.powerset) : i ∉ b :=
      fun m => hi (Finset.mem_powerset.mp hb m)
    have h₁ : (∑ b ∈ s.powerset, chainPolynomial (insert i s\b)) =
        ∑ b ∈ s.powerset, chainPolynomial (insert i (s\b)) := by
      exact Finset.sum_congr rfl fun b hb => by rw [Finset.insert_sdiff_of_notMem _ (absent b hb)]
    have h₂ : (∑ b ∈ s.powerset, chainPolynomial (insert i s\insert i b)) =
        ∑ b ∈ s.powerset, chainPolynomial (s\b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.insert_sdiff_insert,Finset.sdiff_insert,
        Finset.erase_eq_of_notMem (show i ∉ s\b from fun e => hi (Finset.mem_sdiff.mp e).1)]
    rw [h₁,h₂,sum_parts,sum_parts,Finset.sdiff_empty] at h
    have h₃ : (∑ b ∈ parts s, chainPolynomial (insert i (s\b))) =
        (1-X)*(R+X*(derivative R)) := by
      have h₄ (b : Finset ι) (hb : b ∈ parts s) :
          chainPolynomial (insert i (s\b)) =
            (1-X)*(chainPolynomial (s\b)+X*derivative (chainPolynomial (s\b))) :=
        ih (s\b) (smaller s hb) (fun e => hi (Finset.mem_sdiff.mp e).1)
      rw [Finset.sum_congr rfl h₄,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      dsimp only [R]
      rw [derivative_sum]
    rw [h₃] at h
    change (1-X)*chainPolynomial (insert i s)+X*((1-X)*(R+X*derivative R) +
      chainPolynomial (insert i s)+(R+F)) = 1 at h
    change chainPolynomial (insert i s) = (1-X)*(F+X*derivative F)
    rw [derivF]
    linear_combination h - recF

theorem cumulant_cut (s : Finset ι) {i : ι} (hi : i ∈ s) :
    cumulant s = X*chainPolynomial (s.erase i) := by
  apply Polynomial.funext
  intro x
  rw [cumulant,chainPolynomial,eval_mul,eval_X,eval_finsetSum,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  have h := Continuum.BlockRotation.cut s i hi (fun l => -sign l*x^l.length) (by
    intro l hl
    simp [sign,List.length_rotate])
  calc
    _ = ∑ l ∈ partitions s, (-sign l*x^l.length)/(l.length:ℝ) := by
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ l ∈ chains (s.erase i), -sign (complete s l)*x^(complete s l).length := h
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [complete,sign_cons,List.length_cons,pow_succ]
      ring

def auxiliary : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => (1-X)*(auxiliary n+X*derivative (auxiliary n))

theorem chain_card (s : Finset ι) : chainPolynomial s = auxiliary s.card := by
  induction s using Finset.induction_on with
  | empty => exact chain_empty
  | @insert i s hi ih => rw [chain_insert s hi,ih,Finset.card_insert_of_notMem hi,auxiliary]

/-- The index starts at zero, so `bern 0` is the first cumulant. -/
def bern (n : ℕ) : ℝ[X] := X*auxiliary n

theorem cumulant_card (s : Finset ι) {i : ι} (hi : i ∈ s) :
    cumulant s = bern (s.card-1) := by
  rw [cumulant_cut s hi,chain_card,Finset.card_erase_of_mem hi,bern]

theorem bern_univ (n : ℕ) : cumulant (Finset.univ : Finset (Fin (n+1))) = bern n := by
  rw [cumulant_card _ (Finset.mem_univ (0 : Fin (n+1))),Finset.card_univ,Fintype.card_fin]
  simp

@[simp] theorem bern_zero : bern 0 = X := by simp [bern,auxiliary]

theorem bern_succ (n : ℕ) : bern (n+1) = X*(1-X)*derivative (bern n) := by
  rw [bern,auxiliary,bern,derivative_mul,derivative_X,one_mul]
  ring

@[simp] theorem bern_one : bern 1 = X*(1-X) := by rw [show (1:ℕ)=0+1 by rfl,bern_succ,bern_zero,derivative_X,mul_one]

theorem cumulant_insert (s : Finset ι) (hs : s.Nonempty) {i : ι} (hi : i ∉ s) :
    cumulant (insert i s) = X*(1-X)*derivative (cumulant s) := by
  obtain ⟨j,hj⟩ := hs
  rw [cumulant_card _ (Finset.mem_insert_self i s),cumulant_card s hj,Finset.card_insert_of_notMem hi]
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨j,hj⟩
  rw [show s.card+1-1=(s.card-1)+1 by omega,bern_succ]

end Lattice.ColdPolynomial
