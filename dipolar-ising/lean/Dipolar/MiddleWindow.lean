module

public import Dipolar.MiddleCosts
public import Dipolar.MiddleRank
public import Dipolar.Middle39
public import Dipolar.Middle40
public import Dipolar.Middle41

/-!
# A spectral lower bound on all frequencies at intermediate widths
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
open Dipolar.WindowProfile (Zone Inside)
open Dipolar.PhysicalNode (cost)
open Dipolar.EdgeIntervals (Verified Table)
open Dipolar.HeatWindow (clip)
open Dipolar.MiddleCosts (Paid Faces)
namespace Dipolar.MiddleWindow

variable {h : ℕ} {x y T : ℝ}

theorem table (p : 32 ≤ h) (q : h ≤ 41) : Faces (49/2500) h := by
  interval_cases h
  · exact MiddleCosts.faces (by decide) Middle32.data Middle32.face Middle32.tip
  · exact MiddleCosts.faces (by decide) Middle33.data Middle33.face Middle33.tip
  · exact MiddleCosts.faces (by decide) Middle34.data Middle34.face Middle34.tip
  · exact MiddleCosts.faces (by decide) Middle35.data Middle35.face Middle35.tip
  · exact MiddleCosts.faces (by decide) Middle36.data Middle36.face Middle36.tip
  · exact MiddleCosts.faces (by decide) Middle37.data Middle37.face Middle37.tip
  · exact MiddleCosts.faces (by decide) Middle38.data Middle38.face Middle38.tip
  · exact MiddleCosts.faces (by decide) Middle39.data Middle39.face Middle39.tip
  · exact MiddleCosts.faces (by decide) Middle40.data Middle40.face Middle40.tip
  · exact MiddleCosts.faces (by decide) Middle41.data Middle41.face Middle41.tip

theorem ordered (w : 32 ≤ h) (z : 0 ≤ T) (faces : Faces T h)
    (m : ∀ {u v : ℝ}, Inside .near (width h*u) (width h*v) → Paid T .near h u v) (i : x ∈ Icc 0 π) (j : y ∈ Icc 0 π) (s : y ≤ x) :
    kept T x y ≤ Z h (TriangleLift.split h) x y := by
  obtain ⟨p,t,q⟩ := location (by omega : 2 ≤ h)
  obtain ⟨a,b⟩ := zeros h
  have f : 1 ≤ h := by omega
  rcases le_total (first h) y with d | d
  · have e : first h ∈ Icc 0 (third h) := ⟨p.le,t⟩
    have k := faces.top
    rw [Paid,PhysicalNode.high_price] at k
    exact clip f z (increasing p.le (d.trans s) i.2) (increasing p.le d j.2)
      (a.trans_le (StripeContact.positive f _)) (a.trans_le (StripeContact.positive f _))
      (radius (by omega) e ⟨p.le,le_rfl⟩) (le_trans (add_le_add le_rfl (TriangleCap.cap h _ x y)) k)
  have e : y ∈ Icc 0 (first h) := ⟨j.1,d⟩
  rcases le_total (third h) x with v | v
  · have g : third h ∈ Icc 0 (third h) := ⟨p.le.trans t,le_rfl⟩
    have k := faces.side y e
    rw [Paid,PhysicalNode.side_price] at k
    exact clip f z (increasing g.1 v i.2) le_rfl (b.trans_le (StripeContact.positive f _)) le_rfl
      (radius (by omega) g e) (le_trans (add_le_add le_rfl
        (TriangleCap.directional h (legal h) x y)) k)
  have g : x ∈ Icc 0 (third h) := ⟨i.1,v⟩
  exact clip f z le_rfl le_rfl le_rfl le_rfl (radius (by omega) g e) (m (interior w g e))

theorem full (w : 32 ≤ h) (z : 0 ≤ T) (faces : Faces T h)
    (m : ∀ {u v : ℝ}, Inside .near (width h*u) (width h*v) → Paid T .near h u v) (x y : ℝ) :
    kept T x y ≤ Z h (TriangleLift.split h) x y := by
  have e (t : ℝ) : X t = X (arccos (cos t)) := by
    rw [X,X,cos_arccos (neg_one_le_cos t) (cos_le_one t)]
  have a (t : ℝ) : arccos (cos t) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  rw [NodeComparison.canonical (e x) (e y),HeatWindow.canonical z (e x) (e y)]
  rcases le_total (arccos (cos y)) (arccos (cos x)) with u|u
  · exact ordered w z faces @m (a x) (a y) u
  rw [TriangleSymbol.symmetric,HeatWindow.swap]
  exact ordered w z faces @m (a y) (a x) u


theorem first_range (p : 32 ≤ h) (x y : ℝ) :
    kept (49/2500) x y ≤ Z h (TriangleLift.split h) x y := by
  by_cases l : h ≤ 41
  · exact full p (by norm_num) (table p l) (fun u => MiddleCosts.early p u) x y
  have j : 42 ≤ h := by omega
  exact full p (by norm_num)
    ⟨fun _ e => MiddleCosts.later j (face p e),MiddleCosts.later j (vertex p)⟩
    (fun u => MiddleCosts.later j u) x y

theorem next_range (p : 45 ≤ h) (x y : ℝ) :
    kept (1/64) x y ≤ Z h (TriangleLift.split h) x y := by
  have j : 32 ≤ h := by omega
  exact full j (by norm_num)
    ⟨fun _ e => MiddleCosts.last p (face j e),MiddleCosts.last p (vertex j)⟩
    (fun u => MiddleCosts.last p u) x y

end Dipolar.MiddleWindow
