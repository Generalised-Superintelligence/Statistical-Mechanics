module

public import Dipolar.HeatBalance

/-!
# A uniform spectral comparison for every width from sixty onward
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.StripeContact Dipolar.TriangleLift Dipolar.TriangleSymbol
open Dipolar.SecondPolynomial (X)
open Dipolar.NodeComparison Dipolar.NodeWindow
open Dipolar.TailMoments (width)
open Dipolar.HeatRetained (kept)
open Dipolar.HeatBalance (time)
open Dipolar.ReferenceReduction
namespace Dipolar.HeatWindow

variable {h : ℕ} {x y u v z T : ℝ}

theorem clip (w : 1 ≤ h) (a : 0 ≤ T) (i : X u ≤ X x) (j : X v ≤ X y)
    (r : R h u ≤ R h x) (s : R h v ≤ R h y)
    (e : X z = X u + X v)
    (c : kept T u v + P h (TriangleLift.split h) x y ≤ gain h u v z) :
    kept T x y ≤ Z h (TriangleLift.split h) x y := by
  have t := CornerCore.identity w u v z
  have b := CornerCore.near e
  have f := mul_nonneg (SecondPolynomial.range u).1 (SecondPolynomial.range v).1
  norm_num [CornerCore.angular,EdgeIntervals.unit] at b
  unfold Z CornerRows.sum at t
  unfold Z
  unfold gain at c
  linarith only [t,b,c,f,StripeContact.positive w z,HeatRetained.recovery a i j,r,s]

theorem ordered (w : 60 ≤ h) (i : x ∈ Icc 0 π) (j : y ∈ Icc 0 π) (s : y ≤ x) :
    kept (time 5 h) x y ≤ Z h (TriangleLift.split h) x y := by
  obtain ⟨p,t,q⟩ := location (by omega : 2 ≤ h)
  obtain ⟨a,b⟩ := zeros h
  have f : 1 ≤ h := by omega
  have l : 32 ≤ h := by omega
  have r : 60 ≤ width h := by
    unfold width
    linarith only [show (60:ℝ) ≤ h by exact_mod_cast w]
  have z := (HeatBalance.positive (by norm_num : (0:ℝ) < 5) h).le
  have m {q : WindowProfile.Zone} {u v : ℝ}
      (g : WindowProfile.Inside q (width h*u) (width h*v)) :=
    HeatBalance.paid l (by norm_num) r (by norm_num : (0:ℝ) < 5) g (HeatBalance.five q)
  rcases le_total (first h) y with d | d
  · have e : first h ∈ Icc 0 (third h) := ⟨p.le,t⟩
    have k := m (vertex l)
    rw [PhysicalNode.high_price] at k
    exact clip f z (increasing p.le (d.trans s) i.2) (increasing p.le d j.2)
      (a.trans_le (StripeContact.positive f _)) (a.trans_le (StripeContact.positive f _))
      (radius (by omega) e ⟨p.le,le_rfl⟩) (le_trans (add_le_add le_rfl (TriangleCap.cap h _ x y)) k)
  have e : y ∈ Icc 0 (first h) := ⟨j.1,d⟩
  rcases le_total (third h) x with v | v
  · have g : third h ∈ Icc 0 (third h) := ⟨p.le.trans t,le_rfl⟩
    have k := m (face l e)
    rw [PhysicalNode.side_price] at k
    exact clip f z (increasing g.1 v i.2) le_rfl (b.trans_le (StripeContact.positive f _)) le_rfl
      (radius (by omega) g e) (le_trans (add_le_add le_rfl
        (TriangleCap.directional h (legal h) x y)) k)
  have g : x ∈ Icc 0 (third h) := ⟨i.1,v⟩
  exact clip f z le_rfl le_rfl le_rfl le_rfl (radius (by omega) g e) (m (interior l g e))

theorem canonical (a : 0 ≤ T) (i : X x = X u) (j : X y = X v) :
    kept T x y = kept T u v := by
  linarith only [HeatRetained.recovery a i.le j.le,HeatRetained.recovery a i.ge j.ge,
    MixedOrder.both i.ge j.ge,MixedOrder.both i.le j.le]

theorem swap (T x y : ℝ) : kept T x y = kept T y x := by
  unfold kept
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by unfold HeatRetained.kernel;ring

theorem full (w : 60 ≤ h) (x y : ℝ) :
    kept (time 5 h) x y ≤ Z h (TriangleLift.split h) x y := by
  have e (t : ℝ) : X t = X (arccos (cos t)) := by
    rw [X,X,cos_arccos (neg_one_le_cos t) (cos_le_one t)]
  have a (t : ℝ) : arccos (cos t) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have p := HeatBalance.positive (by norm_num : (0:ℝ) < 5) h
  rw [NodeComparison.canonical (e x) (e y),canonical p.le (e x) (e y)]
  rcases le_total (arccos (cos y)) (arccos (cos x)) with u|u
  · exact ordered w (a x) (a y) u
  rw [TriangleSymbol.symmetric,swap]
  exact ordered w (a y) (a x) u

theorem pays (w : 60 ≤ h) (N : ℕ) :
    MixedBudget.Pays h (HeatCoefficients.square (time 5 h) N) :=
  fun x y => (HeatSquare.compare (HeatBalance.positive (by norm_num) h) x y N).trans (full w x y)

end Dipolar.HeatWindow
