module

public import Dipolar.Diagonal
public import Dipolar.StripeGeometry
public import Dipolar.TiledSquare

/-!
# Rigidity of two adjacent binomial factors

If both factors annihilate a word in product, its period divides
twice the product of the widths. No boundedness, integrality, or spectral
representation is needed. The difference after the proposed period is
antiperiodic for *both* widths, hence constant and equal to zero.
-/

@[expose] public section
noncomputable section
open Function Dipolar.Stationary Dipolar.AxialSum Dipolar.StripeGeometry
open Dipolar.TiledSquare Dipolar.Diagonal Dipolar.IntegerFilter
open Dipolar.PlaneKernel (Site)
open Dipolar.Board (coord)

namespace Dipolar.AdjacentPeriod

def Four (f : ℤ → ℝ) (a b : ℤ) :=
  ∀ t, f t + f (t+a) + f (t+b) + f (t+(a+b)) = 0

theorem first {f : ℤ → ℝ} {a b : ℤ} (e : Four f a b) :
    Periodic (fun t => f t + f (t+b)) (2*a) := by
  have p (t : ℤ) : f (t+a) + f (t+a+b) = -(f t + f (t+b)) := by
    rw [add_assoc]
    linarith only [e t]
  intro t
  dsimp only
  rw [two_mul,← add_assoc,p,p,neg_neg]

theorem rigid {f : ℤ → ℝ} (h : ℤ) (e : Four f h (h+1)) :
    Periodic f (2*h*(h+1)) := by
  have t : Four f (h+1) h := by
    intro i
    rw [add_comm (h+1) h]
    linarith only [e i]
  let L := 2*h*(h+1)
  have a : Periodic (fun i => f i + f (i+h)) L := by
    simpa [L,show h*(2*(h+1)) = 2*h*(h+1) by ring] using (first t).int_mul h
  have b : Periodic (fun i => f i + f (i+(h+1))) L := by
    simpa [L,show (h+1)*(2*h) = 2*h*(h+1) by ring] using (first e).int_mul (h+1)
  let d (i : ℤ) := f (i+L)-f i
  have u (i : ℤ) : d (i+h) = -d i := by
    unfold d
    rw [add_right_comm i h L]
    linarith only [a i]
  have v (i : ℤ) : d (i+(h+1)) = -d i := by
    unfold d
    rw [add_right_comm i (h+1) L]
    linarith only [b i]
  have p : Periodic d 1 := by
    intro i
    have g := u (i+1)
    rw [add_assoc,add_comm (1:ℤ),v] at g
    exact (neg_inj.mp g).symm
  have r : Periodic d h := by simpa using p.int_mul h
  intro i
  have c : d i = 0 := by linarith only [u i,r i]
  exact sub_eq_zero.mp c

theorem wrap_eq {α : Type*} {f : ℤ → α} {l : ℤ} (p : Periodic f l) (t : ℤ) :
    f (t % l) = f t := by
  have q := (p.zsmul (t/l)) (t%l)
  simpa only [zsmul_eq_mul,Int.cast_id,mul_comm _ l,Int.emod_add_mul_ediv] using q.symm

variable {h n : ℕ} {x : Config} {v : Bool}

def word (v : Bool) (x : Config) (t : ℤ) := spin (along v t) x

theorem read (p : profile v x) (a : Site) : spin a x = word v x (coord v a) := by
  unfold word spin
  rw [p a]

theorem detect (p : profile v x) (h : ℕ) (t : ℤ) :
    output (filters h) (shift (along v t) x) =
      4 * (word v x t + word v x (t+h) + word v x (t+((h:ℤ)+1)) +
        word v x (t+((h:ℤ)+((h:ℤ)+1)))) := by
  simp only [filters,output,shift_add,spin_shift,zero_add,read p,coord_add,coord_along]
  cases v <;> simp [coord,add_comm,add_left_comm,add_assoc] <;> ring

theorem from_period (p : profile v x) (r : Periodic (word v x) ((n:ℤ)+1)) :
    tile n x = x := by
  funext a
  have m : coord v (wrap n a) = coord v a % ((n:ℤ)+1) := by cases v <;> rfl
  have u : spin (wrap n a) x = spin a x := by rw [read p,read p a,m,wrap_eq r]
  change x (wrap n a) = x a
  cases l : x (wrap n a) <;> cases q : x a <;> first | rfl | norm_num [spin,l,q] at u

theorem periodic (w : 1 ≤ h) (d : flat x)
    (a : ∀ i, output (filters h) (shift i x) = 0) :
    tile (2*h*(h+1)-1) x = x := by
  obtain ⟨v,p⟩ : ∃ v, profile v x := by
    rcases StripeGeometry.split d with t|t
    · exact ⟨false,t⟩
    · exact ⟨true,t⟩
  have t : Four (word v x) h (h+1) := by
    intro i
    have b := a (along v i)
    rw [detect p] at b
    linarith only [b]
  apply from_period p
  rw [Nat.cast_sub (show 1 ≤ 2*h*(h+1) from (by positivity : 0 < 2*h*(h+1)))]
  push_cast
  rw [sub_add_cancel]
  exact rigid h t

end Dipolar.AdjacentPeriod
