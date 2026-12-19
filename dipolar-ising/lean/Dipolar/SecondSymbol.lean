module

public import Dipolar.SecondCore
public import Dipolar.SecondQuarter
public import Dipolar.SecondBorder

/-!
# A uniform mixed charge of 9/20 at the second transition
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Dipolar.AngularProduct Dipolar.SecondSquare
open Dipolar.StripeContact (R)
open Dipolar.FourierSquare (dipole)
namespace Dipolar.SecondSymbol

variable {x y u : ℝ}

theorem left (v : X x + X y ≤ 2) (a : X u = X x + X y) :
    45/100*(X x*X y) ≤ residual x y := by
  have l := (SecondPolynomial.range x).1
  have m := (SecondPolynomial.range y).1
  have p := mul_nonneg l m
  have s := add_nonneg l m
  have e := SecondSquare.edge a
  have g : 0 ≤ AngularProduct.gap x y u 0 := by rw [e.2];positivity
  have r := coarse u
  rw [node,a] at r
  have k : 0 ≤ R 2 u := by
    have t := (SecondFilter.bounds s v).2
    linarith only [r,t]
  rw [SecondSquare.residual,near_formula x y u a]
  rcases le_total (X x+X y) (5/4) with j|j
  · have d := AngularQuadrature.edge a j
    rcases le_total (X x+X y) 1 with t|t
    · rcases le_total (X x+X y) (1/2) with h|h
      · have b := fine u (by unfold X at a h;linarith)
        rw [node,a,show cos u-1/2 = 1/2-(X x+X y) by rw [← a,X];ring] at b
        have f := SecondCore.small valid_data s h p
        unfold SecondCore.axial at f
        linarith only [b,d,f]
      · linarith only [k,d,SecondCore.middle valid_data h t p]
    · have w : 391/1000 ≤ AngularQuadrature.poly (5/4-(X x+X y)) := by
        have q := sub_nonneg.mpr j
        unfold AngularQuadrature.poly
        linarith only [q,pow_nonneg q 2,pow_nonneg q 3,pow_nonneg q 4]
      linarith only [k,d,p,mul_le_mul_of_nonneg_right w p,
        mul_le_mul_of_nonneg_right (SecondOuter.strip valid_data t v p) p]
  · rcases le_total (X x+X y) (3/2) with t|t
    · linarith only [k,SecondQuarter.edge t e.1 g,e.2,
        mul_le_mul_of_nonneg_right (SecondBorder.lower valid_data j t p) p]
    · linarith only [k,FourierSquare.edge e.1 g,e.2,
        mul_le_mul_of_nonneg_right (SecondBorder.upper valid_data t v p) p]

theorem chord {t : ℝ} (l : 0 ≤ t) (v : t ≤ 2) (a : cos u = 1-t) :
    dipole π 0 - 129/200*t + 43/400*t^2 ≤ dipole u π := by
  have b := EdgeInterpolation.left_mean (t := -(t/2)) u (by linarith) (by linarith) (by linarith)
  have p : EdgeInterpolation.chord (-(t/2)) ≤ 0 := by unfold EdgeInterpolation.chord;nlinarith
  have w := mul_le_mul_of_nonpos_right FirstKernel.first.le p
  unfold EdgeInterpolation.chord at w b
  unfold EdgeInterpolation.base at b
  linarith only [b,w]

theorem right (v : 2 ≤ X x + X y) : 45/100*(X x*X y) ≤ residual x y := by
  obtain ⟨l,r⟩ := SecondPolynomial.range x
  obtain ⟨m,t⟩ := SecondPolynomial.range y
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
  have j := SecondBorder.exterior valid_data SecondData.one d s
    (mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t))
  rw [SecondSquare.residual,far_formula]
  have q : (2-X x)*(2-X y) = X x*X y-2*w := by unfold w;ring
  have f : AngularProduct.gap x y u π = (2-X x)*(2-X y)/4 := by
    unfold AngularProduct.gap coord X;rw [cos_pi];ring
  linarith only [j,FourierSquare.edge e g,chord d s a,q,f]

theorem full (x y : ℝ) : 45/100*(X x*X y) ≤ residual x y := by
  rcases le_total 2 (X x+X y) with v|v
  · exact right v
  let u := arccos (1-(X x+X y))
  have a : X u = X x+X y := by
    have p := add_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
    rw [X,show cos u = 1-(X x+X y) by exact cos_arccos (by linarith) (by linarith)]
    ring
  exact left v a

end Dipolar.SecondSymbol
