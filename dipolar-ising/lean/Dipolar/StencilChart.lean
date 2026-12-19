module

public import Dipolar.StencilCode

/-!
# Projective charts with independent intervals for radius and direction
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
open Dipolar.CornerChart (reflect radius angle axis flip close)
open Dipolar.StencilCode (test)
namespace Dipolar.StencilChart

def part (o : Bool) (r a : ℕ) (tight : Bool) : Part :=
  if o then .outer else if tight && decide (4*r ≤ 5*a) then .core
  else if 2*r ≤ 3*a then .middle else .rim

def tile (k h l r a i m g : ℕ) (A : Data) (z : Table) (o tight : Bool) :=
  let n := 4*h+3
  let u := left k
  let v := right k n
  let d := lit a*(1+u)*(lit (2*m)*(1+v))
  let p := (lit l+lit r*u)*(lit i+lit (i+1)*v)
  let q := (lit l+lit r*u)*(lit (2*m-i)+lit (2*m-(i+1))*v)
  if o then test k n d (2*d-p) (2*d-q) (2*d) .outer h g A z
  else test k n d p q (p+q) (part false r a tight) h g A z

variable {k h l r a i m g b : ℕ} {A : Data} {z : Table} {o tight : Bool} {x y u t w : ℝ}

theorem interior (check : tile k h l r a i m g A z o tight = true)
    (d : Verified h z b) (n : A.n ≤ h)
    (v : 0 < a) (v' : i < m) (j : l/a ≤ t) (e : t < r/a)
    (c : (i:ℝ)/(2*m) ≤ w) (f : w < (i+1:ℝ)/(2*m))
    (hx : X x = reflect o (t*w)) (hy : X y = reflect o (t*(1-w)))
    (hz : X u = radius o t) : 0 ≤ good h g A (part o r a tight) x y u := by
  have aa : (0:ℝ) < a := by exact_mod_cast v
  have mm : (0:ℝ) < 2*m := by
    have : 0 < m := by omega
    positivity
  rw [div_le_iff₀ aa] at j
  rw [lt_div_iff₀ aa] at e
  rw [div_le_iff₀ mm] at c
  rw [lt_div_iff₀ mm] at f
  let U := (t*a-l)/(r-t*a)
  let V := (w*(2*m)-i)/(i+1-w*(2*m))
  have j₁ := sub_pos.mpr e
  have w₁ := sub_pos.mpr f
  have u₁ : 0 ≤ U := div_nonneg (sub_nonneg.mpr j) j₁.le
  have v₁ : 0 ≤ V := div_nonneg (sub_nonneg.mpr c) w₁.le
  let M := 4*h+3
  let B := left k
  let C := right k M
  let D := lit a*(1+B)*(lit (2*m)*(1+C))
  let H := (lit l+lit r*B)*(lit i+lit (i+1)*C)
  let G := (lit l+lit r*B)*(lit (2*m-i)+lit (2*m-(i+1))*C)
  let E := (a:ℝ)*(1+U)*(2*m*(1+V))
  have e₁ : Gives k M U V B U := first
  have e₂ : Gives k M U V C V := second
  have R (j : ℕ) : Gives k M U V (lit j) j := constant _
  have one : Gives k M U V 1 1 := by simpa using! R 1
  have dd : Gives k M U V D E := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using! ((R a).mul (one.add e₁)).mul
      ((R (2*m)).mul (one.add e₂))
  let s : Chart := ⟨k,M,U,V,E,D,u₁,v₁,by unfold E;positivity,dd⟩
  have t₀ : l+(r:ℝ)*U = (a:ℝ)*(1+U)*t := by unfold U;field_simp;ring
  have w₀ : (i:ℝ)+(i+1:ℝ)*V = 2*m*(1+V)*w := by
    have k : ((i:ℝ)+1-w*(2*m))*V = w*(2*m)-i := by unfold V;rw [mul_div_cancel₀ _ w₁.ne']
    linear_combination k
  have w₂ : ((2*m:ℝ)-i)+(2*m-(i+1):ℝ)*V = 2*m*(1+V)*(1-w) := by
    linear_combination -w₀
  have o₀ := (R l).add ((R r).mul e₁)
  have o₁ : At s 1 H (t*w) := by
    have z₁ := o₀.mul ((R i).add ((R (i+1)).mul e₂))
    rw [t₀,Nat.cast_succ,w₀,show (a:ℝ)*(1+U)*t*(2*m*(1+V)*w) = E^1*(t*w) by unfold E;ring] at z₁
    exact z₁
  have o₂ : At s 1 G (t*(1-w)) := by
    have z₂ := o₀.mul ((R (2*m-i)).add ((R (2*m-(i+1))).mul e₂))
    rw [t₀,Nat.cast_sub (by omega : i ≤ 2*m),Nat.cast_sub (by omega : i+1 ≤ 2*m),
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ,w₂,
      show (a:ℝ)*(1+U)*t*(2*m*(1+V)*(1-w)) = E^1*(t*(1-w)) by unfold E;ring] at z₂
    exact z₂
  cases o with
  | false =>
    simp only [reflect,radius,Bool.false_eq_true,ite_false] at hx hy hz
    have ix : At s 1 H (X x) := hx.symm ▸ o₁
    have iy : At s 1 G (X y) := hy.symm ▸ o₂
    have iz : At s 1 (H+G) (X u) := by rw [hz];simpa only [show t*w+t*(1-w) = t by ring] using o₁.add o₂
    exact StencilCode.sound ix iy iz d n check
  | true =>
    simp only [reflect,radius,ite_true] at hx hy hz
    have ix : At s 1 (2*D-H) (X x) := by rw [hx];exact (CornerCode.two s).sub o₁
    have iy : At s 1 (2*D-G) (X y) := by rw [hy];exact (CornerCode.two s).sub o₂
    have iz : At s 1 (2*D) (X u) := by rw [hz];exact CornerCode.two s
    exact StencilCode.sound ix iy iz d n check

end Dipolar.StencilChart
