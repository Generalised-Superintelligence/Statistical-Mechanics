module

public import Dipolar.NodeLocation

/-!
# Coefficient bounds at the clipped frequencies

The two boundary tests use no products of cosine sequences. Their
common denominator therefore needs only 2h powers.
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.EdgeIntervals Dipolar.Packed Dipolar.Homogeneous
open Dipolar.TriangleLift Dipolar.StripeContact Dipolar.HermiteWeights
open Dipolar.SecondPolynomial (X)
open Dipolar.NodeWindow (radial)

namespace Dipolar.ClippedRows

def cost (h : ℕ) (side : Bool) (y : ℝ) :=
  if side then TriangleCap.axis h (TriangleLift.split h) y else 8*mass h

def fee (h n : ℕ) (side : Bool) (y : ℝ) :=
  if h < n then
    if side then 2*(drop (small (TriangleLift.split h) n) y + drop (TriangleLift.split h n) y +
      drop n y)
    else 8
  else 0

def row (h n : ℕ) (side : Bool) (x y z : ℝ) := drop n x + drop n y - drop n z - fee h n side y

def bill (d y : Code) (h n : ℕ) (side : Bool) :=
  let b := Dipolar.TriangleLift.split h n
  let a := small (Dipolar.TriangleLift.split h) n
  let N := 2*h
  if h < n then
    if side then 2*(pad d a N (Homogeneous.diff d y a)+ pad d b N (Homogeneous.diff d y b) + pad d n N (Homogeneous.diff d y n))
    else 8*d^N
  else 0

def expr (d x y : Code) (h n : ℕ) (side : Bool) :=
  pad d n (2*h) (Homogeneous.diff d x n + Homogeneous.diff d y n - Homogeneous.diff d (x+y) n) - bill d y h n side

def rows (k m : ℕ) (d x y : Code) (h : ℕ) (f : Table) (side : Bool) : ℕ → Code
  | 0 => 0
  | n+1 =>
    let t := atIndex f (n+1)
    rows k m d x y h f side n + lower k m t.1 t.2 (expr d x y h (n+1) side)

variable {s : Chart} {p q : Code} {x y z : ℝ} {h n b : ℕ} {f : Table} {side : Bool}

theorem price (v : At s 1 q (X y)) (a : n ≤ 2*h) :
    At s (2*h) (bill s.den q h n side) (fee h n side y) := by
  unfold bill fee
  dsimp only
  by_cases l : h < n
  · simp only [ite_eq_left l]
    obtain ⟨i,j⟩ := legal h n (mem_Ico.mpr ⟨l,by omega⟩)
    simp only [short,mem_Ico] at i j
    cases side
    · have u := (power s (2*h)).times 8
      rw [Nat.cast_ofNat,mul_one] at u
      exact u
    · have u := ((((v.diff (small (TriangleLift.split h) n)).pad
        (show small (TriangleLift.split h) n ≤ 2*h by omega)).add
        ((v.diff (TriangleLift.split h n)).pad (by omega))).add ((v.diff n).pad a)).times 2
      rw [Nat.cast_ofNat] at u
      exact u
  · simp only [ite_eq_right l,At,mul_zero]
    have g : Gives s.k s.m s.u s.v (lit 0) (0:ℝ) := by
      simpa using (constant 0 : Gives s.k s.m s.u s.v _ _)
    exact g

theorem at_row (u : At s 1 p (X x)) (v : At s 1 q (X y)) (e : X z = X x + X y)
    (a : n ≤ 2*h) :
    At s (2*h) (expr s.den p q h n side) (row h n side x y z) := by
  have j : At s 1 (p+q) (X z) := by rw [e];exact u.add v
  exact ((((u.diff n).add (v.diff n)).sub (j.diff n)).pad a).sub (price v a)

theorem combine (h : ℕ) (side : Bool) (x y z : ℝ) :
    ∑ n ∈ all h, H h n * row h n side x y z =
      NodeComparison.gain h x y z - cost h side y := by
  have c : ∑ n ∈ all h, H h n * fee h n side y = cost h side y := by
    rw [HermiteWeights.split h]
    have a : ∑ n ∈ short h, H h n * fee h n side y = 0 := by
      apply sum_eq_zero
      intro n e
      have := (mem_Ico.mp e).2
      simp [fee,show ¬ h < n by omega]
    rw [a,zero_add]
    cases side
    · simp only [cost,Bool.false_eq_true,ite_false,mass,mul_sum]
      exact sum_congr rfl fun n e => by
        simp only [fee,ite_eq_left (show h < n from (mem_Ico.mp e).1),Bool.false_eq_true,ite_false]
        ring
    · simp only [cost,ite_true,TriangleCap.axis,mul_sum]
      exact sum_congr rfl fun n e => by
        simp only [fee,ite_eq_left (show h < n from (mem_Ico.mp e).1),ite_true]
        ring
  simp only [row,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,c]
  rfl

theorem partial_rows (u : At s 1 p (X x)) (v : At s 1 q (X y)) (e : X z = X x + X y)
    (d : Verified h f b) (a : n ≤ 2*h) :
    Bounds s.k s.m s.u s.v (rows s.k s.m s.den p q h f side n)
      (s.d^(2*h) * (unit * ∑ i ∈ Ico 1 (n+1), H h i * row h i side x y z)) := by
  induction n with
  | zero =>
    have g : Gives s.k s.m s.u s.v (lit 0) (0:ℝ) := by
      simpa using (constant 0 : Gives s.k s.m s.u s.v _ _)
    simp only [rows,Nat.zero_add,Ico_self,sum_empty,mul_zero]
    exact g.bound
  | succ n ih =>
    obtain ⟨l,t⟩ := d.weights (n+1) (by omega) a
    have g := at_row (side:=side) u v e a
    unfold At at g
    have j := (ih (by omega)).add (g.lower s.first s.second l t)
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1)]
    convert j using 1 <;> try rfl
    ring

theorem sound (u : At s 1 p (X x)) (v : At s 1 q (X y)) (e : X z = X x + X y)
    (d : Verified h f b)
    (c : pass s.k s.m (rows s.k s.m s.den p q h f side (2*h)) = true) :
    cost h side y ≤ NodeComparison.gain h x y z := by
  have g := (partial_rows (side:=side) u v e d (le_refl (2*h))).nonneg s.first s.second c
  rw [← all,combine] at g
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right g (pow_pos s.positive _)) (by norm_num [unit]))

end Dipolar.ClippedRows
