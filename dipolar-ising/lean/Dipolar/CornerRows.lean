module

public import Dipolar.EdgeIntervals
public import Dipolar.TriangleSymbol

/-!
# Homogeneous polynomials for the axial and triangle costs

One row contains all occurrences of one physical coefficient.
This order matters. Rounding separate copies first would lose the
exact cancellation on the Fourier axes.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.Homogeneous Dipolar.Packed Dipolar.EdgeIntervals
open Dipolar.TriangleLift Dipolar.HermiteWeights Dipolar.StripeContact Dipolar.TriangleSymbol

namespace Dipolar.CornerRows

def deg (h : ℕ) := 4*h+2
def expense (h n : ℕ) (x y : ℝ) :=
  if h < n then TriangleSymbol.price (small (TriangleLift.split h) n) (TriangleLift.split h n) x y else 0

def row (h n : ℕ) (x y z : ℝ) :=
  drop n x + drop n y - drop n z - expense h n x y

def sum (h : ℕ) (x y z : ℝ) :=
  polynomial h x + polynomial h y - polynomial h z - P h (TriangleLift.split h) x y

def cross (d x y : Code) (i j N : ℕ) := pad d (i+j) N (Homogeneous.diff d x i * Homogeneous.diff d y j)

def bill (d x y : Code) (h n : ℕ) :=
  let b := TriangleLift.split h n
  let a := small (TriangleLift.split h) n
  let N := deg h
  if h < n then cross d x y a n N + cross d x y n a N + cross d x y b b N else 0

def expr (d x y z : Code) (h n : ℕ) :=
  pad d n (deg h) (Homogeneous.diff d x n + Homogeneous.diff d y n - Homogeneous.diff d z n) - bill d x y h n

def rows (k m : ℕ) (d x y z : Code) (h : ℕ) (f : Table) : ℕ → Code
  | 0 => 0
  | n+1 =>
    let t := atIndex f (n+1)
    rows k m d x y z h f n + Packed.lower k m t.1 t.2 (expr d x y z h (n+1))

variable {s : Chart} {p q r : Code} {x y z : ℝ} {h n i j N b : ℕ} {f : Table}

theorem coupled (u : At s 1 p (1-cos x)) (v : At s 1 q (1-cos y)) (w : i+j ≤ N) :
    At s N (cross s.den p q i j N) (drop i x * drop j y) :=
  ((u.diff i).mul (v.diff j)).pad w

theorem triangle (u : At s 1 p (1-cos x)) (v : At s 1 q (1-cos y)) (a : n ≤ 2*h) :
    At s (deg h) (bill s.den p q h n) (expense h n x y) := by
  unfold bill expense
  dsimp only
  split
  · rename_i b
    have t : n ∈ long h := mem_Ico.mpr ⟨b,by omega⟩
    obtain ⟨i,j⟩ := legal h n t
    simp only [short,mem_Ico] at i j
    rw [TriangleSymbol.price,lengths (legal h) t]
    exact ((coupled u v (by unfold deg;omega)).add
      (coupled u v (by unfold deg;omega))).add (coupled u v (by unfold deg;omega))
  · rw [At,mul_zero]
    have g : Gives s.k s.m s.u s.v (lit 0) (0:ℝ) := by
      simpa using (constant 0 : Gives s.k s.m s.u s.v _ _)
    exact g

theorem price_row (u : At s 1 p (1-cos x)) (v : At s 1 q (1-cos y))
    (w : At s 1 r (1-cos z)) (a : n ≤ 2*h) :
    At s (deg h) (expr s.den p q r h n) (row h n x y z) :=
  ((((u.diff n).add (v.diff n)).sub (w.diff n)).pad (by unfold deg;omega)).sub
    (triangle u v a)

theorem combine (h : ℕ) (x y z : ℝ) :
    ∑ n ∈ all h, H h n * row h n x y z = sum h x y z := by
  have c : (∑ n ∈ all h, H h n * expense h n x y) = P h (TriangleLift.split h) x y := by
    rw [HermiteWeights.split h]
    have a : ∑ n ∈ short h, H h n * expense h n x y = 0 := by
      apply sum_eq_zero
      intro n e
      have := (mem_Ico.mp e).2
      simp [expense,show ¬ h < n by omega]
    rw [a,zero_add]
    exact sum_congr rfl fun n e => by rw [expense,ite_eq_left (show h < n from (mem_Ico.mp e).1)]
  simp only [row,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,c]
  rfl

theorem partial_rows (u : At s 1 p (1-cos x)) (v : At s 1 q (1-cos y))
    (w : At s 1 r (1-cos z)) (d : Verified h f b) (a : n ≤ 2*h) :
    Bounds s.k s.m s.u s.v (rows s.k s.m s.den p q r h f n)
      (s.d^(deg h) * (unit * ∑ i ∈ Ico 1 (n+1), H h i * row h i x y z)) := by
  induction n with
  | zero =>
    have g : Gives s.k s.m s.u s.v (lit 0) (0:ℝ) := by
      simpa using (constant 0 : Gives s.k s.m s.u s.v _ _)
    simp only [rows,Nat.zero_add,Ico_self,sum_empty,mul_zero]
    exact g.bound
  | succ n ih =>
    obtain ⟨l,t⟩ := d.weights (n+1) (by omega) a
    have g := price_row u v w a
    unfold At at g
    have m := g.lower s.first s.second l t
    have j := (ih (by omega)).add m
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1)]
    convert j using 1 <;> try rfl
    ring

theorem complete (u : At s 1 p (1-cos x)) (v : At s 1 q (1-cos y))
    (w : At s 1 r (1-cos z)) (d : Verified h f b) :
    Bounds s.k s.m s.u s.v (rows s.k s.m s.den p q r h f (2*h))
      (s.d^(deg h) * (unit * sum h x y z)) := by
  rw [← combine]
  exact partial_rows u v w d le_rfl

end Dipolar.CornerRows
