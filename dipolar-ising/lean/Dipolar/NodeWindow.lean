module

public import Dipolar.NodeComparison

/-!
# The bounded region sufficient for a crossing at any width

Only angles in [0, 3π/(h+1)] × [0, π/(h+1)] are used. The three
tests are two-dimensional, one-dimensional and scalar, respectively.
All their expressions are finite weighted sums.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.StripeContact Dipolar.TriangleLift Dipolar.TriangleSymbol
open Dipolar.SecondPolynomial (X)
open Dipolar.NodeComparison

namespace Dipolar.NodeWindow

def radial (x y : ℝ) := arccos (1 - (X x + X y))

structure Tests (h : ℕ) : Prop where
  near : ∀ x ∈ Icc 0 (third h), ∀ y ∈ Icc 0 (first h),
    P h (TriangleLift.split h) x y ≤ gain h x y (radial x y)
  side : ∀ y ∈ Icc 0 (first h),
    TriangleCap.axis h (TriangleLift.split h) y ≤ gain h (third h) y (radial (third h) y)
  high : 8 * mass h ≤ gain h (first h) (first h) (radial (first h) (first h))

variable {h : ℕ} {x y : ℝ}

theorem radius (w : 5 ≤ h) (i : x ∈ Icc 0 (third h)) (j : y ∈ Icc 0 (first h)) :
    X (radial x y) = X x + X y := by
  have p : (5:ℝ) ≤ h := by exact_mod_cast w
  have t : third h ≤ π / 2 := by
    rw [third,div_le_iff₀ (by positivity : 0 < (h:ℝ)+1)]
    nlinarith only [pi_pos,p]
  have u : X (π/2) = 1 := by rw [X,cos_pi_div_two,sub_zero]
  have a := increasing i.1 (i.2.trans t) (by linarith [pi_pos])
  have b := increasing j.1 (j.2.trans ((location (by omega : 2 ≤ h)).2.1.trans t))
    (by linarith [pi_pos])
  exact CornerChart.axis (add_nonneg (SecondPolynomial.range x).1
    (SecondPolynomial.range y).1) (by linarith only [a,b,u])

theorem ordered (w : 5 ≤ h) (c : Tests h) (i : x ∈ Icc 0 π)
    (j : y ∈ Icc 0 π) (s : y ≤ x) :
    4 * rate h * (X x * X y) ≤ Z h (TriangleLift.split h) x y := by
  obtain ⟨p,t,q⟩ := location (by omega : 2 ≤ h)
  obtain ⟨a,b⟩ := zeros h
  have f : 1 ≤ h := by omega
  rcases le_total (first h) y with u | u
  · have e : first h ∈ Icc 0 (third h) := ⟨p.le,t⟩
    exact pay h (cut le_rfl x) (cut le_rfl y)
      (clip f (increasing p.le (u.trans s) i.2) (increasing p.le u j.2)
        (a.trans_le (StripeContact.positive f _)) (a.trans_le (StripeContact.positive f _))
        (radius w e ⟨p.le,le_rfl⟩) ((TriangleCap.cap h _ x y).trans c.high))
  have d : y ∈ Icc 0 (first h) := ⟨j.1,u⟩
  rcases le_total (third h) x with v | v
  · have e : third h ∈ Icc 0 (third h) := ⟨p.le.trans t,le_rfl⟩
    exact pay h (cut (increasing p.le t q) x) (uncut h y)
      (clip f (increasing e.1 v i.2) le_rfl (b.trans_le (StripeContact.positive f _)) le_rfl
        (radius w e d) ((TriangleCap.directional h (legal h) x y).trans (c.side y d)))
  have e : x ∈ Icc 0 (third h) := ⟨i.1,v⟩
  exact pay h (uncut h x) (uncut h y)
    (clip f le_rfl le_rfl le_rfl le_rfl (radius w e d) (c.near x e y d))

theorem corner (w : 5 ≤ h) (c : Tests h) :
    CrossingCost.Corner h (TriangleLift.split h) (rate h) := by
  intro x y
  change 4 * rate h * (X x * X y) ≤ _
  have e (t : ℝ) : X t = X (arccos (cos t)) := by
    rw [X,X,cos_arccos (neg_one_le_cos t) (cos_le_one t)]
  have a (t : ℝ) : arccos (cos t) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  rw [canonical (e x) (e y),e x,e y]
  rcases le_total (arccos (cos y)) (arccos (cos x)) with p|p
  · exact ordered w c (a x) (a y) p
  · rw [TriangleSymbol.symmetric,mul_comm (X _)]
    exact ordered w c (a y) (a x) p

theorem reduce (w : 5 ≤ h) (c : Tests h) : CornerReduction.Test h :=
  ⟨_,NodeComparison.positive (by omega),corner w c⟩

end Dipolar.NodeWindow
