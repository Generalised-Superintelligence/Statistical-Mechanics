module

public import Dipolar.SecondCentral
public import Dipolar.SecondOuter
public import Dipolar.SecondFilter

/-!
# Full Fourier square at the second crossing

The first region uses the quarter-turn bound on Jacobi factors.
The middle strip uses only their global minimum. Beyond the diagonal
the comparison edge has a staggered coordinate and we use its chord.
-/

@[expose] public section
noncomputable section
open Real
open Dipolar.AngularProduct Dipolar.SecondPolynomial Dipolar.SecondData
open Dipolar.HermiteWeights Dipolar.StripeContact Dipolar.TriangleSymbol
open Dipolar.FourierSquare (dipole)

namespace Dipolar.SecondSquare

def residual (x y : ℝ) := Z 2 (TriangleLift.split 2) x y

def Covers (x y : ℝ) :=
  2/1000*(X x*X y) ≤ residual x y ∧ N (X x)*N (X y)/6250 ≤ residual x y

variable {x y u : ℝ}

theorem edge (a : X u = X x+X y) :
    coord x + coord y = coord u + coord 0 ∧
      AngularProduct.gap x y u 0 = X x*X y/4 := by
  unfold X at a
  unfold AngularProduct.gap coord X
  rw [cos_zero]
  constructor <;> linarith only [a]

theorem left (v : X x + X y ≤ 1) (a : X u = X x + X y) : Covers x y := by
  obtain ⟨l,r⟩ := SecondPolynomial.range x
  obtain ⟨m,t⟩ := SecondPolynomial.range y
  have nn := add_nonneg l m
  have p := mul_nonneg l m
  have e := edge a
  have d := QuarterEdge.edge (x := x) (y := y)
    (by unfold X at m v;linarith) (by unfold X at l v;linarith) e.1
    (by rw [e.2];positivity)
  rw [e.2] at d
  have n := (SecondFilter.bounds nn (by linarith)).2
  have h : 2/1000*(X x*X y) + 2/1000*N (X x+X y) + 14/100*(X x*X y)^2 ≤
      residual x y := by
    rw [residual,near_formula x y u a]
    rcases le_total (X x + X y) (1/2) with k|k
    · have g : 1/2 ≤ cos u := by unfold X at a k;linarith
      have b := fine u g
      rw [node,a,show cos u-1/2 = 1/2-(X x+X y) by rw [← a,X];ring] at b
      linarith only [b,d,SecondCentral.small valid_data nn k p]
    · have b := coarse u
      rw [node,a] at b
      linarith only [b,d,SecondCentral.middle valid_data k v p,n]
  exact ⟨by linarith only [h,n,sq_nonneg (X x*X y)],(SecondFilter.near l r m t v).trans h⟩

theorem strip (v : 1 ≤ X x + X y) (s : X x+X y ≤ 2) (a : X u = X x + X y) :
    Covers x y := by
  obtain ⟨l,r⟩ := SecondPolynomial.range x
  obtain ⟨m,t⟩ := SecondPolynomial.range y
  have p := mul_nonneg l m
  have e := edge a
  have d := FourierSquare.edge e.1 (by rw [e.2];positivity)
  rw [e.2] at d
  have n := (SecondFilter.bounds (add_nonneg l m) s).2
  have b := coarse u
  rw [node,a] at b
  have h : 28/100*(X x*X y) + 2/1000*N (X x+X y) ≤ residual x y := by
    rw [residual,near_formula x y u a]
    linarith only [b,d,n,p,mul_le_mul_of_nonneg_right (SecondOuter.strip valid_data v s p) p]
  exact ⟨by linarith only [h,n,p],(SecondFilter.strip l r m t s).trans h⟩

theorem chord {t : ℝ} (l : 0 ≤ t) (v : t ≤ 2) (a : cos u = 1-t) :
    dipole π 0 - 65/100*t ≤ dipole u π := by
  have b := EdgeInterpolation.left_mean (t := -(t/2)) u (by linarith) (by linarith) (by linarith)
  have p : EdgeInterpolation.chord (-(t/2)) ≤ 0 := by unfold EdgeInterpolation.chord;nlinarith
  have w := mul_le_mul_of_nonpos_right FirstKernel.first.le p
  unfold EdgeInterpolation.chord at w b
  unfold EdgeInterpolation.base at b
  linarith only [l,sq_nonneg t,b,w]

theorem right (v : 2 ≤ X x + X y) : Covers x y := by
  obtain ⟨l,r⟩ := SecondPolynomial.range x
  obtain ⟨m,t⟩ := SecondPolynomial.range y
  have p := mul_nonneg l m
  let w := X x + X y - 2
  have d : 0 ≤ w := sub_nonneg.mpr v
  have s : w ≤ 2 := by unfold w;linarith
  let u := arccos (1-w)
  have a : cos u = 1-w := cos_arccos (by linarith) (by linarith)
  have e : coord x + coord y = coord u + coord π := by
    unfold coord
    rw [a,cos_pi]
    unfold w X
    ring
  have g : 0 ≤ AngularProduct.gap x y u π := by
    have z : coord π = 0 := by norm_num [coord]
    rw [AngularProduct.gap,z,mul_zero,sub_zero]
    exact mul_nonneg (AngularProduct.range _).1 (AngularProduct.range _).1
  have j := SecondOuter.exterior valid_data SecondData.one d s
    (mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t))
  have h : 6/100*(X x*X y) ≤ residual x y := by
    rw [residual,far_formula]
    have q : (2-X x)*(2-X y) = X x*X y-2*w := by unfold w;ring
    linarith only [j,FourierSquare.edge e g,g,chord d s a,q]
  exact ⟨by linarith only [p,h],(SecondFilter.exterior l r m t v).trans h⟩

theorem full (x y : ℝ) : Covers x y := by
  rcases le_total 2 (X x+X y) with v|v
  · exact right v
  let u := arccos (1-(X x+X y))
  have a : X u = X x+X y := by
    have p := add_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
    rw [X,show cos u = 1-(X x+X y) by exact cos_arccos (by linarith) (by linarith)]
    ring
  exact (le_total (X x+X y) 1).elim (fun l => left l a) (fun l => strip l v a)

end Dipolar.SecondSquare
