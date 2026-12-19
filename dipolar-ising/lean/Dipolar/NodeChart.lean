module

public import Dipolar.ClippedRows

/-!
# Projective coordinates for the bounded frequency tests
-/

@[expose] public section
noncomputable section
open Set Real Dipolar.Packed Dipolar.Homogeneous Dipolar.EdgeIntervals
open Dipolar.NodeLocation Dipolar.NodeWindow
open Dipolar.SecondPolynomial (X)

namespace Dipolar.NodeChart

def den (k m h : ℕ) := lit (length h)*(1+left k)*(1+right k m)
def xCode (k m l : ℕ) := (lit l+45*left k)*(1+right k m)
def yCode (k m : ℕ) := 5*right k m*(1+left k)

def near (k h : ℕ) (z : Table) :=
  let m := 4*h+3
  let d := den k m h
  let x := xCode k m 0
  let y := yCode k m
  pass k m (CornerRows.rows k m d x y (x+y) h z (2*h))

def side (k h : ℕ) (z : Table) :=
  let m := 2*h+1
  pass k m (ClippedRows.rows k m (den k m h) (xCode k m 41) (yCode k m) h z true (2*h))

def high (k h : ℕ) (z : Table) :=
  let m := 2*h+1
  let d := lit (10*length h)*(1+left k)
  let x := 48+50*left k
  pass k m (ClippedRows.rows k m d x x h z false (2*h))

variable {x y a l r : ℝ} {k m h b : ℕ} {z : Table}

theorem parameter (p : l ≤ a*x) (q : a*x < r) :
    ∃ u : ℝ, 0 ≤ u ∧ l+r*u=a*(1+u)*x := by
  have f := sub_pos.mpr q
  exact ⟨(a*x-l)/(r-a*x),div_nonneg (sub_nonneg.mpr p) f.le,by field_simp;ring⟩

theorem rectangle (k m : ℕ) {l : ℕ} (i : (l:ℝ) ≤ length h*X x)
    (j : (length h:ℝ)*X x < 45) (q : (length h:ℝ)*X y < 5) :
    ∃ s : Chart, s.k = k ∧ s.m = m ∧ s.den = den k m h ∧
      At s 1 (xCode k m l) (X x) ∧ At s 1 (yCode k m) (X y) := by
  have p : (0:ℝ) < length h := by unfold length;positivity
  obtain ⟨u,pu,e⟩ := parameter i j
  obtain ⟨v,pv,f⟩ := parameter (mul_nonneg p.le (SecondPolynomial.range _).1) q
  rw [zero_add] at f
  have one : Gives k m u v 1 1 := by simpa using! (constant 1 : Gives k m u v _ _)
  have d : Gives k m u v (den k m h) (length h*(1+u)*(1+v)) :=
    ((constant _).mul (one.add first)).mul (one.add second)
  let s : Chart := ⟨k,m,u,v,(length h:ℝ)*(1+u)*(1+v),den k m h,pu,pv,by positivity,d⟩
  refine ⟨s,rfl,rfl,rfl,?_,?_⟩
  · have c := ((constant (k:=k) (m:=m) (x:=u) (y:=v) l).add
      ((constant 45).mul first)).mul (one.add second)
    rw [Nat.cast_ofNat,e,mul_right_comm _ (X x)] at c
    rw [At,pow_one]
    exact c
  · have c := ((constant 5).mul second).mul (one.add first)
    rw [Nat.cast_ofNat,f,mul_right_comm _ (X y),mul_right_comm _ (1+v)] at c
    rw [At,pow_one]
    exact c

theorem bounds (w : 10 ≤ h) (i : x ∈ Icc 0 (NodeComparison.third h))
    (j : y ∈ Icc 0 (NodeComparison.first h)) :
    (length h:ℝ)*X x < 45 ∧ (length h:ℝ)*X y < 5 := by
  obtain ⟨_,t,v⟩ := NodeComparison.location (by omega : 2 ≤ h)
  have p : (0:ℝ) ≤ length h := by positivity
  have l := locate w
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (NodeComparison.increasing i.1 i.2 v) p)
    l.2.2.2,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (NodeComparison.increasing j.1 j.2 (t.trans v)) p) l.2.1⟩

theorem near_ok (w : 10 ≤ h) (d : Verified h z b) (c : near k h z = true)
    (x : ℝ) (i : x ∈ Icc 0 (NodeComparison.third h)) (y : ℝ)
    (j : y ∈ Icc 0 (NodeComparison.first h)) :
    TriangleSymbol.P h (TriangleLift.split h) x y ≤ NodeComparison.gain h x y (radial x y) := by
  obtain ⟨l,r⟩ := bounds w i j
  obtain ⟨s,u,v,t,e,f⟩ := rectangle k (4*h+3) (l:=0)
    (by rw [Nat.cast_zero];exact mul_nonneg (by positivity) (SecondPolynomial.range _).1) l r
  have g : At s 1 (xCode k (4*h+3) 0+yCode k (4*h+3)) (X (radial x y)) := by
    rw [radius (by omega : 5 ≤ h) i j]
    exact e.add f
  have o := (CornerRows.complete e f g d).nonneg s.first s.second (by rw [u,v,t];exact c)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right o (pow_pos s.positive _)) (by norm_num [unit]))

theorem side_ok (w : 10 ≤ h) (d : Verified h z b) (c : side k h z = true)
    (y : ℝ) (j : y ∈ Icc 0 (NodeComparison.first h)) :
    TriangleCap.axis h (TriangleLift.split h) y ≤
      NodeComparison.gain h (NodeComparison.third h) y (radial (NodeComparison.third h) y) := by
  obtain ⟨p,t,_⟩ := NodeComparison.location (by omega : 2 ≤ h)
  have i : NodeComparison.third h ∈ Icc 0 (NodeComparison.third h) := ⟨p.le.trans t,le_rfl⟩
  obtain ⟨l,r⟩ := bounds w i j
  obtain ⟨s,u,v,t,e,f⟩ := rectangle k (2*h+1) (l:=41)
    (by rw [Nat.cast_ofNat];exact (locate w).2.2.1.le) l r
  exact ClippedRows.sound (side:=true) e f (radius (by omega : 5 ≤ h) i j) d
    (by rw [u,v,t];exact c)

theorem high_ok (w : 10 ≤ h) (d : Verified h z b) (c : high k h z = true) :
    let x := NodeComparison.first h
    8 * StripeContact.mass h ≤ NodeComparison.gain h x x (radial x x) := by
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
  exact ClippedRows.sound (side:=false) v v (radius (by omega : 5 ≤ h) ⟨p.le,t⟩ ⟨p.le,le_rfl⟩)
    d c

theorem verified {i j : ℕ} (w : 10 ≤ h) (d : Verified h z b)
    (p : near i h z = true) (q : side j h z = true) (r : high j h z = true) :
    CornerReduction.Test h :=
  reduce (by omega) ⟨near_ok w d p,side_ok w d q,high_ok w d r⟩

end Dipolar.NodeChart
