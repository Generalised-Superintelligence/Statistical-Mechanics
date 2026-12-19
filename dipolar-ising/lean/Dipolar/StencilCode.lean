module

public import Dipolar.StencilAngle

/-!
# Polynomial certificates for the mixed charge
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.EdgeIntervals
open Dipolar.MixedBudget (Weights Pays)
open Dipolar.StripeContact (drop)
open Dipolar.SecondPolynomial (X)
open Dipolar.TriangleSymbol (Z)
open scoped Classical
open Dipolar.Stencil (Data F)
open Dipolar.Packed Dipolar.Homogeneous
open Dipolar.CornerRows (deg)
open Dipolar.FourierSquare (dipole)
open Dipolar.HermiteEdge (nodes)
open Dipolar.StencilAngle (Part price good)
namespace Dipolar.StencilCode

def core (d t : Code) :=
  lit 391000 * d^4 + lit 55250 * (t*d^3) + lit 8375 * (t^2*d^2) +
    lit 1280 * (t^3*d) + lit 179*t^4

def fixed (d p q : Code) (a : Part) (h : ℕ) :=
  match a with
  | .core => pad d 6 (deg h) (core d (lit 5*d - lit 4*(p+q))*(p*q))
  | .middle => pad d 2 (deg h) (lit 290000*(p*q))
  | .rim => pad d 2 (deg h) (lit 205000*(p*q))
  | .outer =>
    let t := p+q-lit 2*d
    pad d 2 (deg h) (lit 205000*((lit 2*d-p)*(lit 2*d-q))-lit 645000*(t*d)+lit 107500*(t*t))

def row (d p q : Code) (A : Data) (h j : ℕ) : ℕ → Code
  | 0 => 0
  | i+1 => row d p q A h j i +
    lit (Stencil.c A i j) * CornerRows.cross d p q (i+1) (j+1) (deg h)
def block (d p q : Code) (A : Data) (h : ℕ) : ℕ → Code
  | 0 => lit A.corner * pad d 2 (deg h) (p*q)
  | j+1 => block d p q A h j + row d p q A h j A.n
def test (k m : ℕ) (d p q r : Code) (part : Part) (h g : ℕ) (A : Data) (z : Table) :=
  pass k m (fixed d p q part h + pad d (2*h+1) (deg h) (lit g * node d r h) -
    block d p q A h A.n + CornerRows.rows k m d p q r h z (2*h))

variable {s : Chart} {p q r : Code} {h g b i j : ℕ} {A : Data} {z : Table}
    {x y u t : ℝ} {part : Part}

theorem core_eval (a : At s 1 p t) :
    At s 4 (core s.den p) (391000+55250*t+8375*t^2+1280*t^3+179*t^4) := by
  have v : At s 1 s.den 1 := by rw [At,pow_one,mul_one];exact s.eval
  have a₂ : At s 2 (p^2) (t^2) := by rw [At,← mul_pow];simpa only [pow_one] using! Gives.pow a 2
  have a₃ : At s 3 (p^3) (t^3) := by rw [At,← mul_pow];simpa only [pow_one] using! Gives.pow a 3
  have a₄ : At s 4 (p^4) (t^4) := by rw [At,← mul_pow];simpa only [pow_one] using! Gives.pow a 4
  have c₀ := (power s 4).times 391000
  have c₁ := (a.mul (power s 3)).times 55250
  have c₂ := (a₂.mul (power s 2)).times 8375
  have c₃ := (a₃.mul v).times 1280
  have c₄ := a₄.times 179
  simpa only [Nat.cast_ofNat,mul_one] using! (((c₀.add c₁).add c₂).add c₃).add c₄

theorem fixed_eval (i : At s 1 p (X x)) (j : At s 1 q (X y)) (a : Part) (v : 1 ≤ h) :
    At s (deg h) (fixed s.den p q a h) (price a (X x) (X y)) := by
  have u : At s 1 s.den 1 := by rw [At,pow_one,mul_one];exact s.eval
  have e : 2 ≤ deg h := by unfold deg;omega
  cases a with
  | core =>
    have t := (u.times 5).sub ((i.add j).times 4)
    rw [Nat.cast_ofNat,Nat.cast_ofNat,mul_one] at t
    exact ((core_eval t).mul (i.mul j)).pad (by unfold deg;omega)
  | middle => exact_mod_cast ((i.mul j).times 290000).pad e
  | rim => exact_mod_cast ((i.mul j).times 205000).pad e
  | outer =>
    have t := (i.add j).sub (CornerCode.two s)
    have a := (((CornerCode.two s).sub i).mul ((CornerCode.two s).sub j)).times 205000
    have b := (t.mul u).times 645000
    have c := (t.mul t).times 107500
    simpa only [Nat.cast_ofNat,mul_one,price,pow_two] using! ((a.sub b).add c).pad e

theorem row_eval (a : At s 1 p (X x)) (d : At s 1 q (X y)) (l : i+j+1 ≤ 2*h) :
    At s (deg h) (row s.den p q A h j i)
      (∑ m ∈ range i, (Stencil.c A m j:ℝ) * (drop (m+1) x * drop (j+1) y)) := by
  induction i with
  | zero =>
    have w : Gives s.k s.m s.u s.v 0 (0:ℝ) := by simpa using! (constant 0 :
      Gives s.k s.m s.u s.v _ _)
    simpa only [range_zero,sum_empty,At,row,mul_zero] using! w
  | succ i ih =>
    rw [sum_range_succ,row]
    exact (ih (by omega)).add ((CornerRows.coupled a d (by unfold deg;omega)).times _)

theorem block_eval (a : At s 1 p (X x)) (d : At s 1 q (X y)) (l : A.n ≤ h) (e : j ≤ A.n) :
    At s (deg h) (block s.den p q A h j)
      (A.corner * (X x * X y) +
        ∑ k ∈ range j, ∑ i ∈ range A.n, (Stencil.c A i k:ℝ) * (drop (i+1) x * drop (k+1) y)) := by
  induction j with
  | zero =>
    rw [range_zero,sum_empty,add_zero]
    exact ((a.mul d).pad (by unfold deg;omega)).times _
  | succ j ih =>
    rw [sum_range_succ,← add_assoc,block]
    exact (ih (by omega)).add (row_eval a d (by omega))

theorem sound (i : At s 1 p (X x)) (j : At s 1 q (X y)) (t : At s 1 r (X u))
    (v : Verified h z b) (l : A.n ≤ h)
    (c : test s.k s.m s.den p q r part h g A z = true) :
    0 ≤ good h g A part x y u := by
  have a := ((fixed_eval i j part v.width).add (((t.node h).times g).pad
    (by unfold deg;omega))).sub (block_eval i j l le_rfl)
  unfold At at a
  have e := (a.bound.add (CornerRows.complete i j t v)).nonneg s.first s.second c
  rw [← mul_add] at e
  exact nonneg_of_mul_nonneg_right e (pow_pos s.positive _)

end Dipolar.StencilCode
