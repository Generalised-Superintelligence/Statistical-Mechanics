module

public import Dipolar.Stencil
public import Dipolar.SecondSymbol

/-!
# The angular comparison on the four radial regions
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
namespace Dipolar.StencilAngle

inductive Part where
  | core | middle | rim | outer
deriving DecidableEq, Repr

def region (q : Part) (x y : ℝ) : Prop :=
  match q with
  | .core => x+y ≤ 5/4
  | .middle => x+y ≤ 3/2
  | .rim => x+y ≤ 2
  | .outer => 2 ≤ x+y

def price (q : Part) (x y : ℝ) : ℝ :=
  match q with
  | .core =>
    let t := 5-4*(x+y)
    (391000 + 55250*t + 8375*t^2 + 1280*t^3 + 179*t^4)*(x*y)
  | .middle => 290000*(x*y)
  | .rim => 205000*(x*y)
  | .outer => 205000*((2-x)*(2-y)) - 645000*(x+y-2) + 107500*(x+y-2)^2

variable {x y z : ℝ} {q : Part}

theorem inside (e : X z = X x + X y) (d : q ≠ .outer) (r : region q (X x) (X y)) :
    price q (X x) (X y) ≤ unit * (dipole x y - dipole z 0) := by
  have v := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  obtain ⟨i,j⟩ := SecondSquare.edge e
  cases q with
  | outer => exact (d rfl).elim
  | rim => exact CornerCore.near e
  | middle =>
    have t := SecondQuarter.edge r i (by rw [j];positivity)
    rw [j] at t
    norm_num [price,unit]
    linarith only [t]
  | core =>
    have t := AngularQuadrature.edge e r
    unfold AngularQuadrature.poly at t
    have p : 0 ≤ 5/4 - (X x + X y) := sub_nonneg.mpr r
    norm_num [price,unit]
    linarith only [t,mul_nonneg (pow_nonneg p 3) v,mul_nonneg (pow_nonneg p 4) v]

theorem outside (e : 2 ≤ X x + X y) :
    price .outer (X x) (X y) ≤ unit * (dipole x y - dipole π 0) := by
  obtain ⟨a,l⟩ := SecondPolynomial.range x
  obtain ⟨b,r⟩ := SecondPolynomial.range y
  let t := X x+X y-2
  have d : 0 ≤ t := sub_nonneg.mpr e
  have c : t ≤ 2 := by unfold t;linarith
  let u := arccos (1-t)
  have m : cos u = 1-t := cos_arccos (by linarith) (by linarith)
  have i : AngularProduct.coord x + AngularProduct.coord y =
      AngularProduct.coord u + AngularProduct.coord π := by
    unfold AngularProduct.coord
    rw [m,cos_pi]
    unfold t X
    ring
  have j : AngularProduct.gap x y u π = (2-X x)*(2-X y)/4 := by
    unfold AngularProduct.gap AngularProduct.coord X
    rw [cos_pi];ring
  have p := FourierSquare.edge i (by
    rw [j]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)) (by norm_num))
  rw [j] at p
  have k := SecondSymbol.chord d c m
  unfold t at k
  norm_num [price,unit]
  linarith only [p,k]

def good (h g : ℕ) (A : Data) (q : Part) (x y z : ℝ) :=
  price q (X x) (X y) + g*nodes h z - F A x y + unit * CornerRows.sum h x y z

theorem transfer {h g b : ℕ} {A : Data} {f : Table} (d : Verified h f b)
    (a : g ≤ b) (t : price q (X x) (X y) ≤ unit * (dipole x y - dipole z 0))
    (p : 0 ≤ good h g A q x y z) : F A x y ≤ unit * Z h (TriangleLift.split h) x y := by
  have e := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a)
    (HermiteEdge.nonnegative h z)).trans (d.edge z)
  rw [CornerCore.identity d.width x y z]
  unfold good at p
  linarith only [e,t,p]

end Dipolar.StencilAngle
