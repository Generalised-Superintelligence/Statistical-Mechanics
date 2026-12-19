module

public import Dipolar.AngularTail

/-!
# The first two and three odd factors

For negative mean cosine we need the change from just the first
factor, with the second held at the edge. For positive mean cosine
we retain the changes of three factors, evaluated at the lower edge.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.AngularProduct
open scoped Classical
open Dipolar.CentralProduct Dipolar.AngularTail
namespace Dipolar.AngularPrefix

def prod (r x y : ℝ) := multiplier r x * multiplier r y
def top (r w : ℝ) := (1-r^2)^2 + 4*r*(1+r)^2*w
def bottom (r s : ℝ) := (1-r)^4 + 4*r*(1-r)^2*s
def first (q s : ℝ) := q^2 * bottom (q^3) s
def three (q w : ℝ) :=
  q^2 * top (q^3) w * top (q^5) w + q^6 * top q w * top (q^5) w +
  q^10 * top q w * top (q^3) w

variable {q x y z u v w : ℝ}

theorem lower (r : ℝ) (p : 0 ≤ r) (u v : ℝ) : 0 ≤ prod r u v :=
  (by positivity : 0 ≤ (1-r)^4).trans (pair_lower p u v)

theorem left (r z : ℝ) : prod r z π = bottom r (coord z) := by
  rw [prod,bottom,multiplier,multiplier,cos_pi,coord]
  ring

theorem right (r z : ℝ) : prod r z 0 = top r (coord z) := by
  rw [prod,top,multiplier,multiplier,cos_zero,coord]
  ring

theorem two (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord u + coord v) :
    16 * gap x y u v * (q^2 * prod (q^3) u v + q^6 * prod q u v) ≤
      delta q x y u v 2 := by
  let g := gap x y u v
  have d (r : ℝ) : prod r x y = prod r u v + 16*r^2*g := by
    exact by unfold prod g; linarith only [slope b r]
  have h' : delta q x y u v 2 =
      prod q x y * prod (q^3) x y - prod q u v * prod (q^3) u v := by
    simp only [delta,product_step p l,raw_zero,mul_one,
      show factor q 0 = q by simp [factor],show factor q 1 = q^3 by unfold factor; ring,prod]
    ring
  rw [h',d,d]
  dsimp [g]
  linarith only [show 0 ≤ q^8 * gap x y u v ^ 2 by positivity]

theorem extra (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v) :
    16 * gap x y u v * (q^2 * prod (q^3) u v * prod (q^5) u v +
      q^6 * prod q u v * prod (q^5) u v + q^10 * prod q u v * prod (q^3) u v) ≤
      delta q x y u v 3 := by
  have a := two p l b
  have t : raw q 2 u * raw q 2 v = prod q u v * prod (q^3) u v := by
    simp only [product_step p l,raw_zero,mul_one,prod,
      show factor q 0 = q by simp [factor],show factor q 1 = q^3 by unfold factor; ring]
    ring
  have k : prod (q^5) u v ≤ prod (q^5) x y := by
    apply sub_nonneg.mp
    rw [prod,prod,slope b]
    positivity
  have m : prod (q^5) u v * delta q x y u v 2 +
      (prod (q^5) x y - prod (q^5) u v) * (prod q u v * prod (q^3) u v) ≤
      delta q x y u v 3 := by
    have e : 0 ≤ delta q x y u v 2 := (by
      have := lower (q^3) (by positivity) u v
      have := lower q p.le u v
      positivity : 0 ≤ 16*gap x y u v*(q^2*prod (q^3) u v + q^6*prod q u v)).trans a
    rw [← t,delta,delta,product_step p l 2,product_step p l 2,product_step p l 2,product_step p l 2,
      show factor q 2 = q^5 by unfold factor; ring]
    have f := mul_nonneg (sub_nonneg.mpr k) e
    unfold prod delta at f
    unfold prod
    linarith only [f]
  have s : prod (q^5) x y - prod (q^5) u v = 16*(q^5)^2*gap x y u v := slope b _
  rw [s] at m
  linarith only [m,mul_le_mul_of_nonneg_left a (lower (q^5) (by positivity) u v)]

end Dipolar.AngularPrefix
