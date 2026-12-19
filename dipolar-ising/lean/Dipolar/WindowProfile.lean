module

public import Dipolar.FrequencyScale

/-!
# Three estimates on one rescaled window

The jump with index 2h+1−j has normalized length n = 2−s where
s = j/(h+1/2). Its two short projections have lengths a and b.
An offset d records the exact integer rounding of the projections.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.Frequency
open Dipolar.WideProfile (B)
open Dipolar.WideEnclosure (A)
open Dipolar.TailMoments (width)

namespace Dipolar.WindowProfile

inductive Zone | near | side | high deriving DecidableEq, Repr

def lowX : Zone → ℕ
  | .near => 0
  | .side => 84
  | .high => 9
def topX : Zone → ℕ
  | .near | .side => 89
  | .high => 10
def lowY : Zone → ℕ
  | .near | .side => 0
  | .high => 9

structure Inside (q : Zone) (x y : ℝ) : Prop where
  left : lowX q ≤ x^2
  right : x^2 ≤ topX q
  bottom : lowY q ≤ y^2
  top : y^2 ≤ 10

def n (s : ℝ) := 2-s
def a (s d : ℝ) := 1-3/4*s-d
def b (s d : ℝ) := 1-1/4*s+d

def fee (q : Zone) (x y s d : ℝ) :=
  match q with
  | .near => drop x (a s d) * drop y (n s) + drop x (n s) * drop y (a s d) +
      drop x (b s d) * drop y (b s d)
  | .side => 2 * (drop y (a s d) + drop y (b s d) + drop y (n s))
  | .high => 8

def price (q : Zone) (x y s d : ℝ) := B s * fee q x y s d
def value (q : Zone) (x y d s : ℝ) :=
  A s * gap x y s + B s * gap x y (n s) - price q x y s d

def residue (i : ℕ) := ((i%4:ℕ):ℝ)/4 - 1/4
def rounding (h i : ℕ) := residue i / width h
def test (q : Zone) (x y : ℝ) (h : ℕ) :=
  (∑ i ∈ Finset.range h, value q x y (rounding h i) (OddMesh.site h i)) / width h

variable {s x y d : ℝ} {q : Zone}

theorem Inside.limit (i : Inside q x y) : x^2+y^2 ≤ 100 := by
  have t : (topX q:ℝ) ≤ 89 := by cases q <;> norm_num [topX]
  linarith only [i.right,i.top,t]

theorem Inside.side (i : Inside .side x y) : 84*y^2 ≤ area x y := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
  simpa [lowX] using i.left

theorem Inside.high (i : Inside .high x y) : 81 ≤ area x y := by
  have l : (9:ℝ) ≤ x^2 := by simpa [lowX] using i.left
  have r : (9:ℝ) ≤ y^2 := by simpa [lowY] using i.bottom
  exact le_trans (by norm_num) (mul_le_mul l r (by norm_num) (sq_nonneg _))

theorem lengths (u : s ∈ Icc (0:ℝ) 1) (e : |d| ≤ 1/64) :
    0 ≤ a s d ∧ 0 ≤ b s d ∧ 1 ≤ n s ∧ n s ≤ 2 := by
  obtain ⟨l,r⟩ := u
  obtain ⟨p,t⟩ := abs_le.mp e
  unfold a b n
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem residue_bound (i : ℕ) : |residue i| ≤ 1/2 := by
  have p : ((i%4:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show i%4 ≤ 3 by omega)
  have l : (0:ℝ) ≤ ((i%4:ℕ):ℝ) := by positivity
  rw [residue,abs_le]
  constructor <;> linarith

theorem small (h i : ℕ) (m : 32 ≤ width h) : |rounding h i| ≤ 1/64 := by
  rw [rounding,abs_div,abs_of_pos (WidePowers.dim _),div_le_iff₀ (WidePowers.dim _)]
  linarith only [residue_bound i,m]

end Dipolar.WindowProfile
