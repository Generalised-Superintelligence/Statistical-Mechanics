module

public import Dipolar.SecondData
public import Dipolar.QuarterEdge

/-!
# The mixed polynomial at the second crossing

Use X = 1 - cos θ and Y = 1 - cos φ. The symmetric correction to
the interpolant depends only on z = X+Y and p = XY. On the far half
of the square we expand instead in t = z-2 and q = (2-X)(2-Y).
-/

@[expose] public section
noncomputable section
open Real Finset
open Dipolar.HermiteWeights Dipolar.TriangleLift Dipolar.TriangleSymbol
open Dipolar.StripeContact Dipolar.HermiteEdge
open Dipolar.FourierSquare (dipole)

namespace Dipolar.SecondPolynomial

def X (x : ℝ) := 1-cos x
def F (z : ℝ) := (1-z)*(1-2*z)
def N (z : ℝ) := 2*(2-z)*F z ^ 2
def D₂ (z : ℝ) := 4*z-2*z^2
def D₃ (z : ℝ) := 9*z-12*z^2+4*z^3
def D₄ (z : ℝ) := 16*z-40*z^2+32*z^3-8*z^4
def L (d a b c z : ℝ) := d*z+a*D₂ z+b*D₃ z+c*D₄ z
def T (b c x y : ℝ) :=
  b * (x*D₃ y + D₃ x*y + D₂ x*D₂ y) +
  c * (D₂ x*D₄ y + D₄ x*D₂ y + D₂ x*D₂ y)
def G (a b c z p : ℝ) :=
  4*a + b*(-10+8*z-4*z^2) + c*(-64+104*z-96*z^2+32*z^3) +
    (4*b+c*(76-32*z-16*z^2))*p + 32*c*p^2
def far (d a b c t q : ℝ) :=
  t*(d + 2*a*(2-t) + b*(-11+12*t-4*t^2) + 8*c*(2-t)*(1-t)^2) +
  q*(4*a+b*(-10+8*t-4*t^2)+c*(16-104*t+96*t^2-32*t^3)) +
  q^2*(4*b+c*(-52+96*t-16*t^2)) + 32*c*q^3

theorem range (x : ℝ) : 0 ≤ X x ∧ X x ≤ 2 :=
  ⟨sub_nonneg.mpr (cos_le_one _),by unfold X;linarith only [neg_one_le_cos x]⟩

theorem first (x : ℝ) : drop 1 x = X x := by simp [drop,X,EdgeSeries.cosine]

theorem second (x : ℝ) : drop 2 x = D₂ (X x) := by
  norm_num [drop,X,EdgeSeries.cosine,cos_two_mul,D₂]
  ring

theorem third (x : ℝ) : drop 3 x = D₃ (X x) := by
  norm_num [drop,X,EdgeSeries.cosine,cos_three_mul,D₃]
  ring

theorem fourth (x : ℝ) : drop 4 x = D₄ (X x) := by
  have h : 4 = (2:ℝ)*2 := by norm_num
  norm_num [drop,EdgeSeries.cosine]
  rw [h,mul_assoc,cos_two_mul,cos_two_mul]
  unfold X D₄
  ring

theorem node (x : ℝ) : nodes 2 x = N (X x) := by
  unfold nodes
  have a := second x
  have b := third x
  unfold drop at a b
  rw [show 2+1 = 3 by rfl,show EdgeSeries.cosine x 2 = 1-D₂ (X x) by linarith,
    show EdgeSeries.cosine x 3 = 1-D₃ (X x) by linarith]
  unfold D₂ D₃ N F
  ring

theorem axis (x : ℝ) :
    polynomial 2 x = L (H 2 1) (H 2 2) (H 2 3) (H 2 4) (X x) := by
  norm_num [polynomial,all,sum_Ico_eq_sum_range,sum_range_succ,L,first,second,third,fourth]

theorem lift (x y : ℝ) : P 2 (TriangleLift.split 2) x y = T (H 2 3) (H 2 4) (X x) (X y) := by
  norm_num [P,long,sum_Ico_eq_sum_range,sum_range_succ,TriangleSymbol.price,TriangleLift.split,small,
    T,first,second,third,fourth]

set_option maxHeartbeats 600000 in
theorem on_edge (d a b c x y : ℝ) :
    L d a b c x + L d a b c y - L d a b c (x+y) - T b c x y =
      G a b c (x+y) (x*y) * (x*y) := by
  unfold L T D₂ D₃ D₄ G
  ring

set_option maxHeartbeats 600000 in
theorem off_edge (d a b c x y : ℝ) :
    L d a b c x + L d a b c y - L d a b c 2 - T b c x y =
      far d a b c (x+y-2) ((2-x)*(2-y)) := by
  unfold L T D₂ D₃ D₄ far
  ring

theorem reduce (x y u : ℝ) :
    Z 2 (TriangleLift.split 2) x y =
      dipole x y - dipole u 0 + R 2 u +
      (polynomial 2 x + polynomial 2 y - polynomial 2 u - P 2 (TriangleLift.split 2) x y) := by
  have v : 1 ≤ 2 := by decide
  rw [Z,exact_edge v,exact_edge v,origin v,exact_edge v,mixed]
  ring

theorem near_formula (x y u : ℝ) (e : X u = X x + X y) :
    Z 2 (TriangleLift.split 2) x y =
      dipole x y - dipole u 0 + R 2 u +
        G (H 2 2) (H 2 3) (H 2 4) (X x+X y) (X x*X y) * (X x*X y) := by
  rw [reduce x y u,axis,axis,axis,lift,e,on_edge]

theorem far_formula (x y : ℝ) :
    Z 2 (TriangleLift.split 2) x y =
      dipole x y - dipole π 0 +
        far (H 2 1) (H 2 2) (H 2 3) (H 2 4) (X x+X y-2) ((2-X x)*(2-X y)) := by
  have e : X π = 2 := by norm_num [X]
  rw [reduce x y π,axis,axis,axis,lift,e,off_edge,
    contact π (h := 2) (by rw [node,e];norm_num [N]),add_zero]

end Dipolar.SecondPolynomial
