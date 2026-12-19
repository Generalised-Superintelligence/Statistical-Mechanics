module

public import Dipolar.DifferenceDegree

/-!
# A defect filter built from a finite average

Let Q be the product of an averaging operator and its adjoint.
Write R = I - Q. Five applications of R kill every polynomial
of degree at most four. The finite geometric sum V gives the
exact identity W = Q V + R⁵ W.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.LatticeDecay
open Dipolar.DifferenceDegree (degree diff)

namespace Dipolar.FiniteFilter

abbrev Kernel := Site → ℝ

def average (S : Finset Site) (f : Kernel) (a : Site) :=
  (∑ i ∈ S ×ˢ S, f (a + (i.1-i.2))) / ((S.card : ℝ)^2)

def reject (S : Finset Site) (f : Kernel) (a : Site) := f a - average S f a

def iterate (S : Finset Site) (f : Kernel) : ℕ → Kernel
  | 0 => f
  | n+1 => reject S (iterate S f n)

def series (S : Finset Site) (f : Kernel) : ℕ → Kernel
  | 0 => fun _ => 0
  | n+1 => fun a => series S f n a + iterate S f n a

def effective (S : Finset Site) := series S interaction 5
def rest (S : Finset Site) := iterate S interaction 5

variable {S : Finset Site} {n : ℕ} {f : Kernel}

theorem split (S : Finset Site) (f : Kernel) (n : ℕ) (a : Site) :
    f a = average S (series S f n) a + iterate S f n a := by
  induction n with
  | zero => simp [series,iterate,average]
  | succ n h =>
    rw [series,iterate,reject]
    unfold average at *
    rw [sum_add_distrib,add_div]
    linarith only [h]

theorem decomposition (S : Finset Site) (a : Site) :
    interaction a = average S (effective S) a + rest S a := split S _ _ _

theorem degree_sum {I : Type} (T : Finset I) (g : I → Kernel)
    (p : ∀ i, degree n (g i)) :
    degree n (fun x => ∑ i ∈ T, g i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using DifferenceDegree.const n 0
  | @insert i t h ih =>
    simp only [sum_insert h]
    exact DifferenceDegree.add (p i) ih

theorem difference (u : S.Nonempty) (f : Kernel) :
    reject S f = fun x =>
      ((S.card:ℝ)^2)⁻¹ * (∑ i ∈ S ×ˢ S, diff (i.1-i.2) f x) := by
  ext x
  simp only [reject,average,diff,sum_sub_distrib,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  have h : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr u
  field_simp

theorem lower (u : S.Nonempty) (p : degree (n+1) f) : degree n (reject S f) := by
  rw [difference u]
  exact DifferenceDegree.scale
    (degree_sum _ (fun i : Site × Site => diff (i.1-i.2) f) (fun _ => p _)) _

theorem cancel (u : S.Nonempty) (p : degree n f) :
    ∀ x, iterate S f (n+1) x = 0 := by
  have h : degree 0 (iterate S f n) := by
    suffices g : ∀ k l : ℕ, degree (l+k) f → degree l (iterate S f k) from
      g n 0 (by simpa)
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      intro l w
      rw [iterate]
      exact lower u (ih (l+1) (by rw [show l+1+k = l+(k+1) by omega]; exact w))
  intro x
  rw [iterate,difference u]
  have a (i : Site × Site) : diff (i.1-i.2) (iterate S f n) x = 0 :=
    sub_eq_zero.mpr (h ..)
  simp [a]

theorem sub (S : Finset Site) (f g : Kernel) (n : ℕ) (x : Site) :
    iterate S (fun a => f a - g a) n x = iterate S f n x - iterate S g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [iterate,reject,average,ih,sum_sub_distrib,sub_div]
    ring

theorem shift (S : Finset Site) (f : Kernel) (n : ℕ) (a x : Site) :
    iterate S (fun z => f (a+z)) n x = iterate S f n (a+x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [iterate,reject,average,ih,add_assoc]

end Dipolar.FiniteFilter
