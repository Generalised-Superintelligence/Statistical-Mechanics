module

public import Dipolar.LatticeDecay

/-!
# Polynomial cancellation by finite differences

Degree at most zero means constant. Each difference in an arbitrary
lattice direction lowers the degree by one. This suffices to cancel
the radial Taylor polynomial with a finite stencil.
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.LatticeDecay
namespace Dipolar.DifferenceDegree

abbrev Field := Site → ℝ

def diff (u : Site) (f : Field) (x : Site) := f x - f (x+u)

def degree : ℕ → Field → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ u, degree n (diff u f)

variable {m n : ℕ} {f g : Field}

theorem const (n : ℕ) (c : ℝ) : degree n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ => rfl
  | succ n h =>
    intro u
    exact h (c-c)

theorem shift (p : degree n f) (u : Site) : degree n (fun x => f (x+u)) := by
  induction n generalizing f with
  | zero => exact fun _ _ => p _ _
  | succ n h =>
    intro v
    have e : diff v (fun x => f (x+u)) = fun x => diff v f (x+u) := by
      ext x; simp [diff,add_right_comm]
    rw [e]
    exact h (p v)

theorem add (p : degree n f) (q : degree n g) :
    degree n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (p x y) (q x y)
  | succ n h =>
    intro u
    have e : diff u (fun x => f x + g x) = fun x => diff u f x + diff u g x := by
      ext x; unfold diff; ring
    rw [e]
    exact h (p u) (q u)

theorem promote (h : degree n f) : degree (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro a x y
    rw [diff,diff,h x y,h (x+a) (y+a)]
  | succ n ih => exact fun a => ih (h a)

theorem raise (h : degree n f) (p : n ≤ m) : degree m f := by
  induction p with
  | refl => exact h
  | step _ h => exact promote h

theorem mul {m n : ℕ} {f g : Field} (p : degree m f) (q : degree n g) : degree (m+n) (fun x => f x * g x) := by
  match m,n with
  | 0,0 => exact fun x y => congrArg₂ (· * ·) (p x y) (q x y)
  | 0,n+1 =>
    rw [Nat.zero_add]
    intro u
    have e : diff u (fun x => f x * g x) = fun x => f x * diff u g x := by
      ext x; rw [diff,diff,p (x+u) x,mul_sub]
    rw [e]
    simpa only [Nat.zero_add] using mul p (q u)
  | m+1,0 =>
    rw [Nat.add_zero]
    intro u
    have e : diff u (fun x => f x * g x) = fun x => diff u f x * g x := by
      ext x; rw [diff,diff,q (x+u) x,sub_mul]
    rw [e]
    exact mul (p u) q
  | m+1,n+1 =>
    rw [show m+1+(n+1) = (m+n+1)+1 by omega]
    intro u
    have e : diff u (fun x => f x * g x) =
        fun x => diff u f x * g x + f (x+u) * diff u g x := by
      ext x; unfold diff; ring
    rw [e]
    have a := mul (p u) q
    have b := mul (shift p u) (q u)
    rw [Nat.add_right_comm m 1 n] at b
    exact add a b
termination_by m+n
decreasing_by all_goals omega

theorem scale (p : degree n f) (a : ℝ) : degree n (fun x => a * f x) := by
  simpa only [Nat.zero_add] using mul (const 0 a) p

theorem sq (p : degree n f) : degree (n+n) (fun x => f x ^ 2) := by
  simpa only [pow_two] using mul p p

theorem radius (a : Site) : degree 2 (fun x => radiusSq (a+x)) := by
  have u : degree 1 (fun x => ((a+x).1:ℝ)) := by
    intro z x y
    simp [diff]
  have v : degree 1 (fun x => ((a+x).2:ℝ)) := by
    intro z x y
    simp [diff]
  exact add (sq u) (sq v)

theorem normalized (a : Site) : degree 2 (change a) := by
  simp only [funext (fun x => (show change a x =
    (radiusSq (a+x) + -radiusSq a) * (radiusSq a)⁻¹ by rw [change,div_eq_mul_inv,sub_eq_add_neg]))]
  exact mul (add (radius a) (const 2 _)) (const 0 _)

theorem taylor (a : Site) : degree 4 (model a) := by
  let f := change a
  have h : degree 2 f := normalized a
  have e : model a = fun x => interaction a *
      ((1 + (-3/2) * f x) + (15/8) * (f x)^2) := by
    ext x
    unfold model LocalTaylor.poly f
    ring
  rw [e]
  exact scale (add (add (const 4 1) (scale (raise h (by decide)) _)) (scale (sq h) _)) _

end Dipolar.DifferenceDegree
