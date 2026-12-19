module

public import Dipolar.SmallArithmetic

/-!
# All two-column competitors exceed the energy cutoff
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
open Dipolar.SmallOverlap (common slope loss)
open Dipolar.SmallMarks (Candidate)
open Dipolar.SmallShapes (block)
open Dipolar.SmallScan (limit)
open Dipolar.SmallArithmetic (cutoff spin_step start cost)
namespace Dipolar.SmallPair

variable {h w r t : ℕ} {x y z a b : ℤ} {A : Finset Site}

theorem single (p : 3 ≤ h) (q : h ≤ 5) (k : w = h ∨ w = h+1)
    (x y : ℤ) (r : ℕ) (u : 0 < r) (m : ℕ) (e : m ≤ r) :
    (base h:ℝ) + m * (rate h w (residue w x):ℝ) ≤
      scale * expense w (s h) (boxAt (x,y) 1 r) := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) ?_))
    (SmallField.affine p q k x y u)
  exact Int.cast_nonneg (SmallField.nonneg p q k (SecondReading.residue_lt (by omega) x))

theorem ordered (p : 3 ≤ h) (q : h ≤ 5) (k : w = h ∨ w = h+1)
    (j : a ≠ b) (g : y+r ≤ z) (u : 0 < r) (v : 0 < t) :
    (cutoff h:ℝ) ≤ scale * expense w (s h) (boxAt (a,y) 1 r ∪ boxAt (b,z) 1 t) := by
  have i := single p q k a y r u 0 (Nat.zero_le _)
  have e := single p q k b z t v 0 (Nat.zero_le _)
  have b' : (cutoff h:ℝ) ≤ 2*base h - 4440000000 := by
    exact_mod_cast SmallArithmetic.split p q
  rw [RunEnergy.union (SecondOrdered.separate j ..)]
  norm_num [scale] at i e ⊢
  linarith only [i,e,b',SecondOrdered.cross j g t (phase w) (s h)]

theorem joined (p : 3 ≤ h) (q : h ≤ 5) (k : w = h ∨ w = h+1)
    (g : residue w x = 0 ∨ residue w x + 2 = w) (u : 0 < r) (v : 0 < t) :
    (cutoff h:ℝ) ≤ scale * expense w (s h) (boxAt (x,y) 1 r ∪ boxAt (x+1,z) 1 t) := by
  obtain ⟨d,e⟩ := SmallOverlap.bounds y z r t
  have i := single p q k x y r u _ d
  have j := single p q k (x+1) z t v _ e
  have a := spin_step (show residue w x + 1 < w by omega)
  rw [Nat.cast_one] at a
  rw [a.2] at j
  have l := SmallOverlap.contact p q (by omega : 0 < w) (by decide : 1 ≤ 1)
    (by omega) a.1 y z r t
  obtain ⟨c,m⟩ := SmallArithmetic.pair p q k _ g
  have b := mul_nonneg (Int.natCast_nonneg (common y z r t)) m
  have s' := Int.cast_nonneg (R:=ℝ) b
  have t' := (Int.cast_le (R:=ℝ)).mpr c
  rw [RunEnergy.union (SecondOrdered.separate (by omega) ..)]
  push_cast at l s' t'
  linarith only [i,j,l,s',t']

theorem exclude (c : Candidate h w A) (e : SmallShapes.neighbors w A) : False := by
  obtain ⟨x,y,z,r,t,u,v,g,rfl⟩ := e
  refine (SmallArithmetic.strict c).not_ge ?_
  rcases g with g|g|⟨_,l|l⟩
  · exact joined c.lo c.hi c.width (.inl g) u v
  · exact joined c.lo c.hi c.width (.inr g) u v
  · exact ordered c.lo c.hi c.width (by omega) l u v
  rw [union_comm]
  exact ordered c.lo c.hi c.width (by omega) l v u

end Dipolar.SmallPair
