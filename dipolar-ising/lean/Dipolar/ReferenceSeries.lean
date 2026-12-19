module

public import Dipolar.TaylorMesh

/-!
# Reading the integer Horner recurrence

The term with index j+1 carries sign (−1)^j. The recurrence starts
with the last coefficient and clears one more denominator per step.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Packed Dipolar.ReferenceCode

namespace Dipolar.ReferenceSeries

variable {k m L n : ℕ} {c : ℕ → Code} {f : ℕ → ℝ} {u v U D W : ℝ}
variable {d x : Code}

theorem accumulate {p : ℕ → Code} {a : ℕ → ℝ}
    (e : ∀ i ∈ range n, Gives k m u v (p i) (a i)) :
    Gives k m u v (accum p n) (∑ i ∈ range n, a i) := by
  induction n with
  | zero =>
    rw [accum,sum_range_zero]
    simpa using! (constant 0 : Gives k m u v _ _)
  | succ n ih =>
    rw [accum,sum_range_succ]
    exact (ih (fun i j => e i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp j))))).add
      (e n (mem_range.mpr (Nat.lt_succ_self _)))

theorem horner (a : Gives k m u v d D) (b : Gives k m u v x (D*U))
    (j : ∀ i < L, Gives k m u v (c (i+1)) (W*f i)) (t : n+1 ≤ L) :
    Gives k m u v (series c d x L (n+1))
      (D^n * W * ∑ i ∈ range (n+1), (-U)^i * f (L-(n+1)+i)) := by
  induction n with
  | zero =>
    rw [series,pow_zero,one_mul,sum_range_one,pow_zero,one_mul,Nat.add_zero]
    simpa only [show L-(0+1)+1=L by omega] using j (L-(0+1)) (by omega)
  | succ n ih =>
    have g := j (L-(n+1+1)) (by omega)
    rw [show L-(n+1+1)+1 = L-(n+1) by omega] at g
    rw [series]
    have e := (g.mul (a.pow (n+1))).sub (b.mul (ih (by omega)))
    rw [sum_range_succ']
    have shift (i : ℕ) :
        (-U)^(i+1)*f (L-(n+1+1)+(i+1)) = -U*((-U)^i * f (L-(n+1)+i)) := by
      rw [show L-(n+1+1)+(i+1) = L-(n+1)+i by omega,pow_succ'];ring
    simp_rw [shift,← mul_sum]
    convert e using 1
    simp only [Nat.add_zero,pow_zero]
    generalize (∑ i ∈ range (n+1), (-U)^i*f (L-(n+1)+i)) = T
    ring

theorem evaluate (a : Gives k m u v d D) (b : Gives k m u v x (D*U))
    (j : ∀ i < L, Gives k m u v (c (i+1)) (W*f i)) (t : 0 < L) :
    Gives k m u v (phase c d x L)
      (D^L * W * ∑ i ∈ range L, (-1:ℝ)^i * U^(i+1) * f i) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  have e := b.mul (horner a b j (le_refl _))
  simp only [Nat.sub_self,Nat.zero_add] at e
  rw [phase]
  have h (i : ℕ) : (-1:ℝ)^i * U^(i+1) * f i = U*((-U)^i*f i) := by
    rw [← neg_one_mul U,mul_pow,pow_succ]
    ring
  simp_rw [h,← mul_sum]
  convert e using 1
  simp only [Nat.succ_eq_add_one]
  ring

end Dipolar.ReferenceSeries
