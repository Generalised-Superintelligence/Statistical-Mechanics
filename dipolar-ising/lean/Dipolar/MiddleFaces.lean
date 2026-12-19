module

public import Dipolar.NodeChart

/-!
# Reserves at the two clipped frequencies
-/

@[expose] public section
noncomputable section
open Set Real Dipolar.Packed Dipolar.Homogeneous Dipolar.EdgeIntervals
open Dipolar.NodeLocation Dipolar.NodeWindow Dipolar.NodeChart
open Dipolar.SecondPolynomial (X)
namespace Dipolar.MiddleFaces

def face (k h : ℕ) (z : Table) :=
  let m := 2*h+1
  let d := den k m h
  let y := yCode k m
  pass k m (ClippedRows.rows k m d (xCode k m 41) y h z true (2*h) -
    4800000 * pad d 1 (2*h) y)

def tip (k h : ℕ) (z : Table) :=
  let m := 2*h+1
  let d := lit (10*length h)*(1+left k)
  let x := 48+50*left k
  pass k m (Dipolar.ClippedRows.rows k m d x x h z false (2*h) - 2500*d^(2*h))

variable {k h b : ℕ} {z : Table}

theorem face_ok (w : 10 ≤ h) (d : Verified h z b) (c : face k h z = true)
    (y : ℝ) (j : y ∈ Icc 0 (NodeComparison.first h)) :
    24/5*X y + TriangleCap.axis h (TriangleLift.split h) y ≤
      NodeComparison.gain h (NodeComparison.third h) y (radial (NodeComparison.third h) y) := by
  obtain ⟨p,t,_⟩ := NodeComparison.location (by omega : 2 ≤ h)
  have i : NodeComparison.third h ∈ Icc 0 (NodeComparison.third h) := ⟨p.le.trans t,le_rfl⟩
  obtain ⟨l,r⟩ := bounds w i j
  obtain ⟨s,u,v,t,e,f⟩ := rectangle k (2*h+1) (l:=41)
    (by rw [Nat.cast_ofNat];exact (locate w).2.2.1.le) l r
  have q := (f.pad (show 1 ≤ 2*h by omega)).times 4800000
  unfold At at q
  have j₁ := radius (by omega : 5 ≤ h) i j
  have g := ((ClippedRows.partial_rows (side:=true) e f j₁ d (le_refl (2*h))).add
    q.neg.bound).nonneg s.first s.second (by rw [u,v,t];exact c)
  rw [← HermiteWeights.all,ClippedRows.combine,← mul_neg,← mul_add] at g
  have a := nonneg_of_mul_nonneg_right g (pow_pos s.positive _)
  norm_num [unit,ClippedRows.cost] at a
  linarith only [a]

theorem tip_ok (w : 10 ≤ h) (d : Verified h z b) (c : tip k h z = true) :
    let x := NodeComparison.first h
    1/400 + 8*StripeContact.mass h ≤ NodeComparison.gain h x x (radial x x) := by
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
  have c₁ := (power s (2*h)).times 2500
  unfold At at c₁
  have z₁ := radius (by omega : 5 ≤ h) (x:=x) (y:=x) ⟨p.le,t⟩ ⟨p.le,le_rfl⟩
  have j := ((ClippedRows.partial_rows (side:=false) v v z₁ d (le_refl (2*h))).add
    c₁.neg.bound).nonneg s.first s.second (by
      exact c)
  rw [← HermiteWeights.all,ClippedRows.combine,← mul_neg,← mul_add] at j
  have a := nonneg_of_mul_nonneg_right j (pow_pos s.positive _)
  norm_num [unit,ClippedRows.cost] at a
  linarith only [a]

end Dipolar.MiddleFaces
