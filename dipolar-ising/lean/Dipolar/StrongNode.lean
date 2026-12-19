module

public import Dipolar.FieldTests
public import Dipolar.NodeChart

/-!
# Exact polynomial checks with a field margin

All coefficients have a common scale of one million. The two subtractions
pay for a uniform quadratic contact estimate and the high-angle gap.
-/

@[expose] public section
noncomputable section
open Set Real Dipolar.Packed Dipolar.Homogeneous Dipolar.EdgeIntervals
open Dipolar.NodeLocation Dipolar.NodeWindow Dipolar.NodeChart Dipolar.FieldTests
open Dipolar.SecondPolynomial (X)
open Dipolar.Diagonal (mid)

namespace Dipolar.StrongNode

def strong (k h : ℕ) (z : Table) :=
  let m := 4*h+3
  let d := den k m h
  let x := xCode k m 0
  let y := yCode k m
  let a := Dipolar.CornerRows.rows k m d x y (x+y) h z (2*h)
  pass k m (a - lit (1000*(2*h+1)^3)*((x*y)*d^(4*h)))
def edge (k h : ℕ) (z : Table) :=
  let m := 2*h+1
  let d := lit (10*length h)*(1+left k)
  let x := 48+50*left k
  pass k m (Dipolar.ClippedRows.rows k m d x x h z false (2*h) - 1000*d^(2*h))

variable {k h b : ℕ} {z : Table}

theorem near_ok (lt : h < 32) (w : 10 ≤ h) (d : Verified h z b) (c : strong k h z = true)
    (x : ℝ) (i : x ∈ Icc 0 (NodeComparison.third h)) (y : ℝ)
    (j : y ∈ Icc 0 (NodeComparison.first h)) :
    extra h * (mid h)^3 * (X x * X y) ≤ CornerRows.sum h x y (radial x y) := by
  obtain ⟨l,r⟩ := bounds w i j
  obtain ⟨s,u,v,t,e,f⟩ := rectangle k (4*h+3) (l:=0)
    (by rw [Nat.cast_zero];exact mul_nonneg (by positivity) (SecondPolynomial.range _).1) l r
  have g : At s 1 (xCode k (4*h+3) 0+yCode k (4*h+3)) (X (radial x y)) := by
    rw [radius (by omega : 5 ≤ h) i j]
    exact e.add f
  have j := ((e.mul f).mul (power s (4*h))).times (1000*(2*h+1)^3)
  rw [show 1+1+4*h = CornerRows.deg h by unfold CornerRows.deg;omega] at j
  unfold At at j
  have q := ((CornerRows.complete e f g d).add j.neg.bound).nonneg s.first s.second (by
    rw [u,v,t]
    exact c)
  rw [← mul_neg,← mul_add] at q
  have a := nonneg_of_mul_nonneg_right q (pow_pos s.positive _)
  norm_num [unit] at a
  rw [extra,ite_eq_left lt,mid]
  linarith only [a]

theorem high_ok (w : 10 ≤ h) (d : Verified h z b) (c : edge k h z = true) :
    let x := NodeComparison.first h
    1/100 ≤ mid h * (NodeComparison.gain h x x (radial x x)-8*StripeContact.mass h) := by
  let x := NodeComparison.first h
  obtain ⟨p,t,_⟩ := NodeComparison.location (by omega : 2 ≤ h)
  obtain ⟨a,l,_⟩ := locate w
  obtain ⟨u,i,e⟩ := parameter a.le (by linarith only [l] :
    10 * (length h:ℝ)*X (NodeComparison.first h) < 50)
  let m := 2*h+1
  have one : Gives k m u 0 1 1 := by simpa using! (constant 1 : Gives k m u 0 _ _)
  have g := (constant (10*length h)).mul (one.add first)
  have r : 0 < length h := by unfold length;positivity
  let s : Chart := ⟨k,m,u,0,↑(10*length h)*(1+u),lit (10*length h)*(1+left k),i,le_rfl,
    by positivity,g⟩
  have v : At s 1 (48+50*left k) (X x) := by
    have q := (constant (k:=k) (m:=m) (x:=u) (y:=0) 48).add ((constant 50).mul first)
    rw [At,pow_one]
    simp only [Nat.cast_ofNat,e] at q
    simpa only [s,x,Nat.cast_mul,Nat.cast_ofNat] using! q
  have c₁ := (power s (2*h)).times 1000
  unfold At at c₁
  have z₁ := radius (by omega : 5 ≤ h) (x:=x) (y:=x) ⟨p.le,t⟩ ⟨p.le,le_rfl⟩
  have j := ((ClippedRows.partial_rows (side:=false) v v z₁ d (le_refl (2*h))).add
    c₁.neg.bound).nonneg s.first s.second (by
      exact c)
  rw [← HermiteWeights.all,ClippedRows.combine,← mul_neg,← mul_add] at j
  have a := nonneg_of_mul_nonneg_right j (pow_pos s.positive _)
  norm_num [unit,ClippedRows.cost] at a
  have mw : (10:ℝ) ≤ mid h :=
    le_trans (by exact_mod_cast w : (10:ℝ) ≤ h) (by unfold mid;linarith)
  change 1/100 ≤ mid h * (NodeComparison.gain h x x (radial x x) - 8*StripeContact.mass h)
  nlinarith only [a,mw]

theorem verified {i j : ℕ} (w : 10 ≤ h) (t : h < 32) (d : Verified h z b)
    (p : strong i h z = true) (q : side j h z = true) (r : edge j h z = true) :
    Strong h :=
  ⟨near_ok t w d p,side_ok w d q,high_ok w d r⟩

end Dipolar.StrongNode
