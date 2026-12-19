module

public import Dipolar.SmallField
public import Dipolar.SecondOrdered

/-!
# An affine lower bound for the interaction of two vertical intervals
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.FirstBand (s)
open Dipolar.OpenHamiltonian (coupling nearest)
open Dipolar.FlipEnergy (link)
open Dipolar.RunEnergy (expense)
open Dipolar.ExactPowers (down scale)
open Dipolar.StripLinks (distance radial)
open Dipolar.SecondReading (residue)
open Dipolar.SmallField (base ceiling rate)
open scoped Classical
namespace Dipolar.SmallOverlap

def common (y z : ℤ) (r t : ℕ) :=
  ((min (y+r:ℤ) (z+t:ℤ)) - max y z).toNat

def hit (a i j : ℤ) : ℤ := if i+a = j then 1 else 0

def radialFee (d k : ℕ) : ℤ := down (d^2+k^2)
def level (h d : ℕ) := radialFee d 0 - if d = 1 then 1000000 * (ceiling h:ℤ) else 0

def weight (h d : ℕ) (i j : ℤ) :=
  level h d * hit 0 i j + ∑ k ∈ Ico 1 h, radialFee d k * (hit k i j + hit (-(k:ℤ)) i j)

def slope (h d : ℕ) := level h d + 2 * ∑ k ∈ Ico 1 h, radialFee d k
def loss (h d : ℕ) := 2 * ∑ k ∈ Ico 1 h, k * radialFee d k

theorem self (y : ℤ) (r : ℕ) : common y y r r = r := by simp [common]

theorem bounds (y z : ℤ) (r t : ℕ) : common y z r t ≤ r ∧ common y z r t ≤ t := by
  unfold common;omega

theorem identity (y z a : ℤ) (r t : ℕ) :
    (∑ i ∈ Ico y (y+r), ∑ j ∈ Ico z (z+t), hit a i j) =
      (common y (z-a) r t:ℤ) := by
  simp only [hit,sum_ite_eq,sum_boole]
  have e : ((Ico y (y+r)).filter fun i => i+a ∈ Ico z (z+t)) =
      Ico y (y+r) ∩ Ico (z-a) (z-a+t) := by
    ext i
    simp only [mem_filter,mem_inter,mem_Ico]
    omega
  rw [e,Ico_inter_Ico,Int.card_Ico]
  rfl

theorem shift_bound (y z : ℤ) (r t k : ℕ) :
    2*((common y z r t:ℤ)-k) ≤
      (common y (z-k) r t:ℤ) + common y (z- -(k:ℤ)) r t := by
  unfold common;omega

theorem accumulated (h d : ℕ) (y z : ℤ) (r t : ℕ) :
    (common y z r t:ℤ) * slope h d - loss h d ≤
      ∑ i ∈ Ico y (y+r), ∑ j ∈ Ico z (z+t), weight h d i j := by
  have e (k : ℕ) : 0 ≤ radialFee d k := by unfold radialFee;omega
  simp only [weight,sum_add_distrib,← mul_sum,identity,sub_zero]
  simp_rw [sum_comm (s:=Ico z (z+t)) (t:=Ico 1 h)]
  rw [sum_comm (s:=Ico y (y+r)) (t:=Ico 1 h)]
  simp only [← mul_sum,sum_add_distrib,identity]
  rw [slope,loss,mul_add,add_sub_assoc,mul_comm (common y z r t:ℤ)]
  refine add_le_add le_rfl ?_
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (shift_bound y z r t k) (e k)]

theorem absolute (i j : ℤ) {k : ℕ} (p : 0 < k) :
    hit k i j + hit (-(k:ℤ)) i j = if (j-i).natAbs = k then 1 else 0 := by
  unfold hit;split_ifs <;> omega

theorem reduce (h d : ℕ) (i j : ℤ) :
    weight h d i j ≤ radialFee d (j-i).natAbs -
      if d = 1 ∧ i = j then 1000000*(ceiling h:ℤ) else 0 := by
  have e : ∑ k ∈ Ico 1 h, radialFee d k * (hit k i j + hit (-(k:ℤ)) i j) =
      if (j-i).natAbs ∈ Ico 1 h then radialFee d (j-i).natAbs else 0 := by
    rw [← sum_ite_eq _ _ (radialFee d)]
    apply sum_congr rfl
    intro k hk
    rw [absolute _ _ (mem_Ico.mp hk).1]
    split <;> simp
  rw [weight,e,hit,add_zero]
  by_cases r : i = j
  · subst j;simp [level]
  have z : 0 ≤ radialFee d (j-i).natAbs := by unfold radialFee;omega
  simp [r]
  split <;> omega

theorem level_test {h d : ℕ} (p : 3 ≤ h) (q : h ≤ 5) (a : 1 ≤ d) (i j : ℤ) :
    (weight h d i j:ℝ) ≤ scale * coupling (s h) (d,j-i) := by
  have m : distance (d,j-i) = d^2+(j-i).natAbs^2 := by simp [distance]
  have v : radiusSq (d,j-i) = 1 ↔ d = 1 ∧ i = j := by
    rw [← radial,m,Nat.cast_eq_one]
    rcases eq_or_lt_of_le a with e|e
    · subst d;simp [sub_eq_zero,eq_comm]
    have k : 1 < d^2 := by nlinarith
    omega
  have b : (radialFee d (j-i).natAbs:ℝ) ≤ scale * interaction (d,j-i) := by
    rw [interaction,← radial,m,radialFee,Int.cast_natCast]
    exact (ExactPowers.enclosure _).1
  refine (Int.cast_le.mpr (reduce h d i j)).trans ?_
  simp only [coupling,OpenHamiltonian.exchange,nearest,v,mul_sub,Int.cast_sub]
  apply sub_le_sub b
  split
  · have g := SmallExchange.high_exchange p q
    interval_cases h <;> norm_num [scale,SmallExchange.major,ceiling] at g ⊢ <;> linarith only [g]
  simp

theorem column (x y : ℤ) (t : ℕ) (f : Site → ℝ) :
    ∑ i ∈ boxAt (x,y) 1 t, f i = ∑ j ∈ Ico y (y+t), f (x,j) := by
  rw [RectangleFlip.boxAt,sum_product]
  have k : Ico x (x+↑(1:ℕ)) = {x} := by ext;simp;omega
  dsimp only
  rw [k,sum_singleton]

theorem contact {h w d : ℕ} {a b : ℤ} (p : 3 ≤ h) (q : h ≤ 5)
    (k : 0 < w) (l : 1 ≤ d) (e : b-a = d) (v : run w b = run w a)
    (y z : ℤ) (r t : ℕ) :
    ((common y z r t:ℤ) * slope h d - loss h d:ℤ) ≤
      (scale:ℝ) * ∑ i ∈ boxAt (a,y) 1 r, ∑ j ∈ boxAt (b,z) 1 t, link (phase w) (s h) i j := by
  refine (Int.cast_le.mpr (accumulated h d y z r t)).trans ?_
  simp only [column,Int.cast_sum,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [link,OrdinaryTie.read k,OrdinaryTie.read k,v,WallProfile.square,mul_one,
    Prod.mk_sub_mk,e]
  exact level_test p q l i j

end Dipolar.SmallOverlap
