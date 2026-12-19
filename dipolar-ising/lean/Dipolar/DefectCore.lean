module

public import Dipolar.DefectChannels
public import Dipolar.PowerMask

/-!
# Collecting the affine terms into a finite-range interaction

The path expansion has infinitely many starting displacements. Its
constant and first-order terms use just the displacements in a fixed
square, independent of the size of the alteration. Here we sum their
coefficients once and for all.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.FiniteFilter Dipolar.PeriodPath
open Dipolar.LatticeDecay

namespace Dipolar.DefectCore

variable (P : Exponent)

def region (n : ℕ) : Finset Site :=
  let I := Finset.Icc (-3*(n:ℤ)) (3*(n:ℤ))
  I ×ˢ I

def unit (b a : Site) : ℝ := if a = b then 1 else 0

variable {n : ℕ} {S : Finset Site}

def outside (B : Finset Site) (g : Kernel) (a : Site) := if a ∈ B then 0 else g a

def coefficient (p : 0 < n) (S B : Finset Site) (b : Site) :=
  ∑' a, outside B (P.rest S) a * core p (unit b) a

theorem member {a : Site} (h : size a ≤ 3*n) : a ∈ region n := by
  unfold size at h
  simp only [region,mem_product,mem_Icc]
  omega

theorem read (f : Kernel) {a : Site} (h : size a ≤ 3*n) :
    ∑ b ∈ region n, unit b a * f b = f a := by
  simp [unit,ite_mul,member h]

theorem affine (a : Site) (L : List Site) (f : Kernel) (h : size a ≤ 2*n)
    (moves : ∀ u ∈ L, Move n u) :
    ∑ b ∈ region n, linear (unit b) a L * f b = linear f a L := by
  induction L with
  | nil => simpa [linear] using read (n := n) (a := a) f (by omega)
  | cons u l ih =>
    have m := length (moves u (List.mem_cons_self ..))
    have r := add a u
    have e (g : Kernel) : linear g a (u::l) = linear g a l + (g (a+u) - g a) := by
      simp only [linear,List.map_cons,List.sum_cons]
      ring
    simp_rw [e,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
    rw [ih (fun v hv => moves v (List.mem_cons_of_mem _ hv)),
      read f (by omega),read f (by omega)]

theorem expand (p : 0 < n) (f : Kernel) (a : Site) :
    ∑ b ∈ region n, core p (unit b) a * f b = core p f a :=
  affine _ _ f (path p a).small (path p a).allowed

theorem weight_bound (p : 0 < n) (b a : Site) :
    |core p (unit b) a| ≤ scale a := by
  let d := path p a
  have u (i) : unit b i ∈ Set.Icc (0:ℝ) 1 := by unfold unit; split <;> simp
  have h (L : List Site) :
      |(L.map fun v => unit b (d.base+v) - unit b d.base).sum| ≤ (L.length : ℝ) := by
    induction L with
    | nil => simp
    | cons v l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have e : |unit b (d.base+v) - unit b d.base| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [(u (d.base+v)).1,(u (d.base+v)).2,(u d.base).1,(u d.base).2]
      exact (abs_add_le ..).trans ((add_le_add e ih).trans (add_comm ..).le)
  change |linear _ d.base d.steps| ≤ _
  unfold linear scale
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (u d.base).1,add_comm (↑(size a) : ℝ)]
  exact add_le_add (u d.base).2 ((h _).trans (by exact_mod_cast d.short))

theorem outside_bound (B : Finset Site) (g : Kernel) (a : Site) : |outside B g a| ≤ |g a| := by
  unfold outside
  split <;> simp

theorem summable_weight (p : 0 < n) (u : S.Nonempty) (B : Finset Site) (b : Site) :
    Summable (fun a => outside B (P.rest S) a * core p (unit b) a) := by
  refine (PowerMask.cubic P u).of_norm_bounded ?_
  intro a
  rw [Real.norm_eq_abs,abs_mul,mul_comm (scale a ^ 3)]
  exact mul_le_mul (outside_bound ..) ((weight_bound p b a).trans
    (le_self_pow₀ (one _) (by decide))) (abs_nonneg _) (abs_nonneg _)

theorem collect (p : 0 < n) (u : S.Nonempty) (B : Finset Site) (f : Kernel) :
    HasSum (fun a => outside B (P.rest S) a * core p f a)
      (∑ b ∈ region n, coefficient P p S B b * f b) := by
  have h := hasSum_sum (s := region n) (fun b _ =>
    ((summable_weight P p u B b).hasSum.mul_right (f b)))
  have r (a : Site) :
      (∑ b ∈ region n, outside B (P.rest S) a * core p (unit b) a * f b)
        = outside B (P.rest S) a * core p f a := by
    simp_rw [mul_assoc,← mul_sum,expand p f a]
  simp only [r] at h
  exact h

end Dipolar.DefectCore
