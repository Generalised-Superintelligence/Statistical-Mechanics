module

public import Dipolar.MarkInteraction

/-!
# Uniform pressure estimates with a change of background

Both the surface comparison and the response to an arbitrary
admissible table cost a constant times the perimeter. The second
estimate uses no information about the labels of objects outside
the hole.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.StaticField Dipolar.MarkInteraction Dipolar.HullSource
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullTests Thermal.HullBounds
namespace Dipolar.HoleField

variable {W Γ : Type*} [Zero W] [Fintype Γ] [DecidableEq Γ]
variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ}
variable {v r : Site → ℝ} {D Q : Finset Site} {h : Γ → ℝ} {Y : Site → Γ → ℝ}
variable {η : ℝ} {n : ℕ}
variable (u : System G T m v r)
variable (d : Dilute G (valid m v r G T) η (mass (v+r)))
variable (p : Neutral G (valid m v r G T) Q (test m T) Y n)

include u d p in
theorem mean (b : D ⊆ Q) (t : valid m v r G T D h) :
    |avg G D 0 h| ≤ (4*n*mass v + first r)*η*perimeter D := by
  obtain ⟨z,l,c⟩ := decompose t u.unit
  let f := combine D z (test m T)
  have e := absent u.main (shorter u) m G T Q
  have a := DistributedTest.small d (d.restrict e b) c (pos (shorter u) D)
  have x : |avg G D 0 f| ≤ mass v * (4*n*η*perimeter D) := by
    unfold f
    rw [expected]
    exact (HullTilt.small G D 0 z (test m T)
      (fun i hi => (l i hi).trans (cap u.main D i))).trans
      (mul_le_mul_of_nonneg_left (means d e p b) (BoundaryBudget.positive u.main))
  have q : avg G D 0 (h - f) = avg G D 0 h - avg G D 0 f := by
    simp only [avg,HullGas.expect,total,Pi.sub_apply,sum_sub_distrib,mul_sub]
  have y := a.trans (mul_le_mul_of_nonneg_left (absolute u.nn u.short D) d.rare)
  refine (SoftChannel.triangle _ (avg G D 0 f)).trans ?_
  rw [← q]
  exact (add_le_add y x).trans (le_of_eq (by ring))

include u d p in
theorem field (b : D ⊆ Q) (t : valid m v r G T D h) :
    |log (Z G D h) - log (Z G D 0)| ≤ TwoMoments.coeff n v r η * perimeter D ∧
    avg G D h h ≤ TwoMoments.coeff n v r η * perimeter D := by
  have q := abs_le.mp (mean u d p b t)
  obtain ⟨f,k,l⟩ := DistributedTest.along d (fun _ e => ray t e)
    (cover u.main (shorter u) t u.unit)
  have y := mul_le_mul_of_nonneg_left (squared (TwoMoments.total (channels u)) D)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) d.rare)
  have x := mul_nonneg (mul_nonneg d.rare (sq_nonneg (half (v+r))))
    (Nat.cast_nonneg (α := ℝ) (perimeter D))
  unfold TwoMoments.coeff
  rw [abs_le]
  exact ⟨⟨by linarith only [q.1,f,x],by linarith only [q.2,k,y,x]⟩,
    by linarith only [q.2,l,y]⟩

include u d p in
theorem source : HullSurface.Source G Q (TwoMoments.coeff n v r η) := by
  intro D b A l
  have k := transfer u (RemoteRows.cut (HullCut.exterior (D := D) l) D)
  have q := field u d p ((HullCut.subset ..).trans b) k
  refine ⟨?_,q.2.trans ?_⟩
  · exact (neg_le.mp (abs_le.mp q.1).1).trans' (by rw [neg_sub]; exact le_rfl)
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (TwoMoments.positive (channels u) d.rare n) (by norm_num))
      (by positivity)

end Dipolar.HoleField
