module

public import Dipolar.CornerRows
public import Dipolar.CornerReduction

/-!
# The common comparison on the two halves of the Fourier square

The near edge ends at cosine 1−X−Y. Beyond X+Y = 2 use the estimate
along the edge with one frequency π. In both cases the cost in the
certificate pays for corners and the diagonal filter simultaneously.
-/

@[expose] public section
noncomputable section
open Real Dipolar.HermiteEdge Dipolar.StripeContact Dipolar.TriangleSymbol
open Dipolar.SecondPolynomial (X)
open Dipolar.FourierSquare (dipole)
open Dipolar.EdgeIntervals (unit)
open Dipolar.AngularProduct (coord)
open Dipolar.Diagonal (slope)

namespace Dipolar.CornerCore

def angular (outer : Bool) (a b : ℝ) :=
  if outer then 205000*((2-a)*(2-b)) - 650000*(a+b-2) else 205000*(a*b)

def fixed (h : ℕ) (outer : Bool) (g f : ℕ) (x y z : ℝ) :=
  angular outer (X x) (X y) - 2000*(X x*X y) + g*nodes h z - f*(nodes h x*nodes h y)

def Enough (h g f : ℕ) (outer : Bool) (x y z : ℝ) :=
  0 ≤ fixed h outer g f x y z + unit * CornerRows.sum h x y z

def Paid (h f : ℕ) (x y : ℝ) :=
  2000*(X x*X y) + f*(nodes h x*nodes h y) ≤ unit*Z h (TriangleLift.split h) x y

def Complete (h f : ℕ) := ∀ x y, Paid h f x y

variable {h g f b : ℕ} {x y z : ℝ} {outer : Bool}

theorem identity (w : 1 ≤ h) (x y z : ℝ) :
    Z h (TriangleLift.split h) x y =
      dipole x y - dipole z 0 + R h z + CornerRows.sum h x y z := by
  rw [CornerRows.sum,Z,exact_edge w,exact_edge w,origin w,exact_edge w,mixed]
  ring

theorem near (e : X z = X x + X y) :
    angular false (X x) (X y) ≤ unit * (dipole x y - dipole z 0) := by
  have p := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  obtain ⟨i,j⟩ := SecondSquare.edge e
  have t := FourierSquare.edge i (by rw [j];positivity)
  rw [j] at t
  norm_num [unit,angular]
  linarith only [t]

theorem far (e : 2 ≤ X x + X y) :
    angular true (X x) (X y) ≤ unit * (dipole x y - dipole π 0) := by
  obtain ⟨a,l⟩ := SecondPolynomial.range x
  obtain ⟨b,r⟩ := SecondPolynomial.range y
  let w := X x + X y - 2
  have d : 0 ≤ w := sub_nonneg.mpr e
  have c : w ≤ 2 := by unfold w;linarith
  let u := arccos (1-w)
  have g : cos u = 1-w := cos_arccos (by linarith) (by linarith)
  have i : coord x + coord y = coord u + coord π := by
    rw [coord,coord,coord,coord,g,cos_pi]
    unfold w X
    ring
  have j : AngularProduct.gap x y u π = (2-X x)*(2-X y)/4 := by
    unfold AngularProduct.gap coord X
    rw [cos_pi]
    ring
  have t := FourierSquare.edge i (by
    rw [j]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)) (by norm_num))
  rw [j] at t
  have k := SecondSquare.chord d c g
  unfold w at k
  norm_num [unit,angular]
  linarith only [t,k]

theorem pay {z₀ : EdgeIntervals.Table} (v : EdgeIntervals.Verified h z₀ b)
    (i : g ≤ b) (p : angular outer (X x) (X y) ≤ unit * (dipole x y - dipole z 0))
    (q : Enough h g f outer x y z) : Paid h f x y := by
  have t := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i)
    (HermiteEdge.nonnegative h z)).trans (v.edge z)
  rw [Paid,identity v.width x y z]
  unfold Enough fixed at q
  linarith only [p,q,t]

theorem swap (e : Paid h f x y) : Paid h f y x := by
  rwa [Paid,TriangleSymbol.symmetric,mul_comm (X y),mul_comm (nodes h y)]

theorem corner (v : Complete h f) : CrossingCost.Corner h (TriangleLift.split h) (1/2000) := by
  intro x y
  have p := mul_nonneg (by positivity : (0:ℝ) ≤ f)
    (mul_nonneg (HermiteEdge.nonnegative h x) (HermiteEdge.nonnegative h y))
  have a := v x y
  norm_num [Paid,unit,X] at a
  linarith only [p,a]

theorem stable (v : Complete h f) (c : unit * slope h * h^2 ≤ (f:ℝ)) :
    Diagonal.Stable h (TriangleLift.split h) (slope h) := by
  intro k x y _
  have p := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  have n := mul_nonneg (HermiteEdge.nonnegative h x) (HermiteEdge.nonnegative h y)
  have e := Diagonal.length h k
  have a := pow_le_pow_left₀ (norm_nonneg _) e 2
  have r := (mul_le_mul_of_nonneg_left a
    (by unfold Diagonal.slope Diagonal.mid;positivity : 0 ≤ (unit:ℝ)*slope h)).trans c
  have t := v x y
  unfold Paid at t
  apply le_of_mul_le_mul_left _ (by norm_num [unit] : 0 < (unit:ℝ))
  linarith only [mul_le_mul_of_nonneg_right r n,t,p]

theorem tests (w : 1 ≤ h) (v : Complete h f) (c : unit * slope h * h^2 ≤ (f:ℝ)) :
    StripeBands.FieldTest h := CornerReduction.field_test w (corner v) (stable v c)

end Dipolar.CornerCore
