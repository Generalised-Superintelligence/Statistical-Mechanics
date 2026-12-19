module

public import Dipolar.FieldShift

/-!
# From clipped tests to field stability

Clipping both variables leaves a constant gap. Clipping only one
retains the full axial remainder in that variable. Inside the near
rectangle the signed transfer estimate pays for the change of radius.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.Diagonal Dipolar.HermiteEdge Dipolar.StripeContact
open Dipolar.FieldAmplitude Dipolar.NodeComparison Dipolar.NodeWindow
open Dipolar.FieldTests Dipolar.TriangleSymbol Dipolar.TriangleLift
open Dipolar.SecondPolynomial (X)

namespace Dipolar.FieldAssembly

variable {h : ℕ} {x y u v z d : ℝ}

theorem retain (w : 1 ≤ h) (i : X u ≤ X x) (j : X v ≤ X y)
    (e : X z = X u + X v) :
    R h x - R h u + (R h y - R h v) + R h z +
      (gain h u v z - P h (TriangleLift.split h) x y) ≤ Z h (TriangleLift.split h) x y := by
  have a := CornerCore.identity w u v z
  have b := CornerCore.near e
  have f := mul_nonneg (SecondPolynomial.range u).1 (SecondPolynomial.range v).1
  norm_num [CornerCore.angular,EdgeIntervals.unit] at b
  unfold Z CornerRows.sum at a
  unfold Z gain
  linarith only [a,b,f,MixedOrder.both i j]

theorem radial_bound (w : 10 ≤ h) (p : 0 ≤ d) (b : d*(4 + scaled h z) ≤ 23) :
    d * nodes h z ≤ 115 * mid h * R h z := by
  have a := mul_le_mul_of_nonneg_left (FieldMoment.uniform w z) p
  have q := mul_le_mul_of_nonneg_right b
    (mul_nonneg (FieldTests.positive h).le (StripeContact.positive (by omega : 1 ≤ h) z))
  unfold scaled at q
  linarith only [a,q]

theorem two (w : 10 ≤ h) (c : Strong h) (i : x ∈ Icc 0 π) (j : y ∈ Icc 0 π)
    (u : first h ≤ y) (s : y ≤ x) :
    1/100 ≤ mid h * Z h (TriangleLift.split h) x y := by
  obtain ⟨p,t,_⟩ := location (by omega : 2 ≤ h)
  let z := radial (first h) (first h)
  have f : 1 ≤ h := by omega
  have r := retain f (increasing p.le (u.trans s) i.2) (increasing p.le u j.2)
    (radius (by omega : 5 ≤ h) ⟨p.le,t⟩ ⟨p.le,le_rfl⟩)
  have a : gain h (first h) (first h) z - 8*mass h ≤ Z h (TriangleLift.split h) x y := by
    linarith only [r,(zeros h).1,TriangleCap.cap h (TriangleLift.split h) x y,
      StripeContact.positive f x,StripeContact.positive f y,StripeContact.positive f z]
  exact c.high.trans (mul_le_mul_of_nonneg_left a (FieldTests.positive h).le)

theorem one (w : 10 ≤ h) (c : Strong h) (i : x ∈ Icc 0 π)
    (j : y ∈ Icc 0 (first h)) (v : third h ≤ x) :
    R h x ≤ Z h (TriangleLift.split h) x y := by
  obtain ⟨p,t,_⟩ := location (by omega : 2 ≤ h)
  have f : 1 ≤ h := by omega
  have r := retain f (increasing (p.le.trans t) v i.2) le_rfl
    (radius (by omega : 5 ≤ h) ⟨p.le.trans t,le_rfl⟩ j)
  linarith only [r,(zeros h).2,(TriangleCap.directional h (legal h) x y).trans (c.side y j),
    StripeContact.positive f (radial (third h) y)]

theorem near (w : 10 ≤ h) (c : Strong h) (i : x ∈ Icc 0 (third h))
    (j : y ∈ Icc 0 (first h)) (s : y ≤ x) (b : Window h x y d) :
    d * nodes h x ≤ 400 * mid h * Z h (TriangleLift.split h) x y := by
  let z := radial x y
  have e : X z = X x + X y := radius (by omega : 5 ≤ h) i j
  have r := retain (by omega : 1 ≤ h) le_rfl le_rfl e
  have g := c.near x i y j
  unfold CornerRows.sum at g
  unfold gain at r
  have l : R h z + extra h * (mid h)^3 * (X x * X y) ≤ Z h (TriangleLift.split h) x y := by
    linarith only [g,r]
  have a : d*(4+scaled h z) ≤ 23 := by
    rw [scaled,e,mul_add (mid h ^ 2),← add_assoc]
    exact b.limit (small w i j).2
  have u := radial_bound w b.lower a
  have v := mul_le_mul_of_nonneg_left (FieldShift.transport w i j s) b.lower
  have t : 0 ≤ extra h := by unfold extra;split <;> norm_num
  have q := mul_le_mul_of_nonneg_right b.upper
    (mul_nonneg t (mul_nonneg (FieldAmplitude.positive h x) (FieldAmplitude.positive h y)))
  have f := mul_le_mul_of_nonneg_left l (FieldTests.positive h).le
  have k := mul_nonneg (FieldTests.positive h).le (StripeContact.positive (by omega : 1 ≤ h) z)
  unfold scaled at v q
  dsimp only [z] at *
  linarith only [u,v,q,f,k]

theorem ordered (w : 10 ≤ h) (c : Strong h) (i : x ∈ Icc 0 π)
    (j : y ∈ Icc 0 π) (s : y ≤ x) (b : Window h x y d) :
    d * (nodes h x * nodes h y) ≤ 1600 * mid h * Z h (TriangleLift.split h) x y := by
  have q := mul_le_mul_of_nonneg_left (FieldShift.cap h y)
    (mul_nonneg b.lower (nonnegative h x))
  suffices v : d * nodes h x ≤ 400 * mid h * Z h (TriangleLift.split h) x y by
    linarith only [q,v]
  rcases le_total (first h) y with u|u
  · have l := mul_le_mul b.upper (FieldShift.cap h x) (nonnegative _ _) zero_le_one
    linarith only [l,two w c i j u s]
  have a : y ∈ Icc 0 (first h) := ⟨j.1,u⟩
  rcases le_total (third h) x with v|v
  · have p := location (by omega : 2 ≤ h)
    have f := b.limit (small w (x:=first h) ⟨p.1.le,p.2.1⟩ a).2
    have t : d*(4+scaled h x) ≤ 23 := by
      linarith only [f,mul_nonneg b.lower (FieldAmplitude.positive h y)]
    have m := FieldTests.positive h
    have r := mul_le_mul_of_nonneg_left (one w c i a v) m.le
    linarith only [radial_bound w b.lower t,r,
      mul_nonneg m.le (StripeContact.positive (by omega : 1 ≤ h) x)]
  exact near w c ⟨i.1,v⟩ a s b

theorem stable (w : 10 ≤ h) (c : Strong h) :
    Stable h (TriangleLift.split h) (slope h) := by
  intro k x y a
  have e (t : ℝ) : X t = X (arccos (cos t)) := by
    rw [X,X,cos_arccos (neg_one_le_cos t) (cos_le_one t)]
  have l (t : ℝ) : nodes h t = nodes h (arccos (cos t)) := by
    simp only [nodes,CornerChart.same (e t)]
  have i (t : ℝ) : arccos (cos t) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have o := off_axis h a
  have r : ratio h k * (nodes h x * nodes h y) ≤ 1600 * mid h * Z h (TriangleLift.split h) x y := by
    rw [canonical (e x) (e y),l x,l y]
    rcases le_total (arccos (cos y)) (arccos (cos x)) with p|p
    · exact ordered w c (i x) (i y) p (window h (e x) (e y) o)
    · rw [TriangleSymbol.symmetric,mul_comm (nodes h _)]
      rw [add_comm x y] at o
      exact ordered w c (i y) (i x) p (window h (e y) (e x) o)
  have m := FieldTests.positive h
  unfold ratio at r
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < mid h ^ 2)] at r
  rw [Diagonal.slope,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1600*mid h ^ 3)]
  linarith only [r]

theorem cost (w : 10 ≤ h) (c : Strong h) :
    CrossingCost.Cost h (rate h) (field h) :=
  Diagonal.certificate (CornerReduction.lift (by omega)) (corner (by omega) c.weak) (stable w c)

end Dipolar.FieldAssembly
