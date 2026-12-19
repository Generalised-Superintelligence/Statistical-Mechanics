module

public import Lattice.CropTransferCore

/-! Transfer of the normalized finite-width statistic to its
all-coordinate difference, with exact compatibility of shift means. -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Continuum.WidthOperator
open Lattice.Crystal Lattice.ConvexSample Lattice.CropBox

namespace Lattice.CropTransfer

variable {d : Type*} [Fintype d]

/-- Shift averaging commutes with every side-width difference. -/
theorem mean_estimate (q : Finset (Grid d) → ℝ)
    (A : (d → ℝ) → Finset (Grid d)) (n : ℕ)
    (hI : ∀ w, IntegrableOn (fun θ => value q (A θ) n w) unitCell) :
    ShiftTrace.mean (fun B => estimate q B n) A =
      applyAll (fun w => ShiftTrace.mean (fun B => value q B n w) A) :=
  integral_all (μ := volume.restrict unitCell) (fun θ => value q (A θ) n) hI

theorem deviation_all (q : Finset (Grid d) → ℝ)
    (A : (d → ℝ) → Finset (Grid d)) (n : ℕ)
    (hI : ∀ w, IntegrableOn (fun θ => value q (A θ) n w) unitCell) (θ : d → ℝ) :
    applyAll (fun w => value q (A θ) n w -
      ShiftTrace.mean (fun B => value q B n w) A) =
      estimate q (A θ) n - ShiftTrace.mean (fun B => estimate q B n) A := by
  rw [mean_estimate q A n hI]
  exact all_sub _ _

/-- A pointwise deviation bound at every admissible width implies
the corresponding bound for the all-coordinate estimator. -/
theorem pointwise (q : Finset (Grid d) → ℝ)
    (A : (d → ℝ) → Finset (Grid d)) (n : ℕ)
    (hI : ∀ w, IntegrableOn (fun θ => value q (A θ) n w) unitCell)
    (θ : d → ℝ) {J : ℝ}
    (h : ∀ w, Valid w → |value q (A θ) n w-
      ShiftTrace.mean (fun B => value q B n w) A| ≤ J) :
    |estimate q (A θ) n - ShiftTrace.mean (fun B => estimate q B n) A| ≤
      (2:ℝ)^Fintype.card d*J := by
  rw [← deviation_all q A n hI θ]
  exact all_bound _ h

/-- The integrated absolute deviation also transfers with exactly
the same factor per coordinate. -/
theorem integrated (q : Finset (Grid d) → ℝ)
    (A : (d → ℝ) → Finset (Grid d)) (n : ℕ)
    (hI : ∀ w, IntegrableOn (fun θ => value q (A θ) n w) unitCell) {J : ℝ}
    (h : ∀ w, Valid w → (∫ θ in unitCell, |value q (A θ) n w-
      ShiftTrace.mean (fun B => value q B n w) A|) ≤ J) :
    (∫ θ in unitCell, |estimate q (A θ) n -
      ShiftTrace.mean (fun B => estimate q B n) A|) ≤ (2:ℝ)^Fintype.card d*J := by
  let F (θ w : d → ℝ) := value q (A θ) n w - ShiftTrace.mean (fun B => value q B n w) A
  have hF (w : d → ℝ) : IntegrableOn (fun θ => F θ w) unitCell := by
    have hc : IntegrableOn (fun _ : d → ℝ => ShiftTrace.mean (fun B => value q B n w) A) unitCell :=
      integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
    exact (hI w).sub hc
  have hb := all_l1 (μ := volume.restrict unitCell) F hF h
  exact (by
    simpa only [F,deviation_all q A n hI] using hb)

/-- The exact averaging identity holds for arbitrary bounded open
lattice sampling windows, without regularity assumptions on q. -/
theorem mean_sites (q : Finset (Grid d) → ℝ) {D : Set (d → ℝ)} (op : IsOpen D)
    (bd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L) (n : ℕ) :
    ShiftTrace.mean (fun B => estimate q B n) (sites bd L) =
      applyAll (fun w => ShiftTrace.mean (fun B => value q B n w) (sites bd L)) :=
  mean_estimate q (sites bd L) n (fun w => ShiftTrace.sites_integrable op bd p (fun B => value q B n w))

theorem pointwise_sites (q : Finset (Grid d) → ℝ)
    {D : Set (d → ℝ)} (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) (n : ℕ) (θ : d → ℝ) {J : ℝ}
    (h : ∀ w, Valid w → |value q (sites bd L θ) n w-
      ShiftTrace.mean (fun B => value q B n w) (sites bd L)| ≤ J) :
    |estimate q (sites bd L θ) n - ShiftTrace.mean (fun B => estimate q B n) (sites bd L)| ≤
      (2:ℝ)^Fintype.card d*J :=
  pointwise q (sites bd L) n (fun w => ShiftTrace.sites_integrable op bd p (fun B => value q B n w)) θ h

theorem integrated_sites (q : Finset (Grid d) → ℝ)
    {D : Set (d → ℝ)} (op : IsOpen D) (bd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) (n : ℕ) {J : ℝ}
    (h : ∀ w, Valid w → (∫ θ in unitCell, |value q (sites bd L θ) n w-
      ShiftTrace.mean (fun B => value q B n w) (sites bd L)|) ≤ J) :
    (∫ θ in unitCell, |estimate q (sites bd L θ) n -
      ShiftTrace.mean (fun B => estimate q B n) (sites bd L)|) ≤ (2:ℝ)^Fintype.card d*J :=
  integrated q (sites bd L) n (fun w => ShiftTrace.sites_integrable op bd p (fun B => value q B n w)) h

/-- The mean transfer also permits independent scaling or different
statistics and sampling maps. -/
theorem mean_compare (q q' : Finset (Grid d) → ℝ)
    (A A' : (d → ℝ) → Finset (Grid d)) (n n' : ℕ)
    (hI : ∀ w, IntegrableOn (fun θ => value q (A θ) n w) unitCell)
    (hI' : ∀ w, IntegrableOn (fun θ => value q' (A' θ) n' w) unitCell)
    (c c' : ℝ) {J : ℝ}
    (h : ∀ w, Valid w → |c*ShiftTrace.mean (fun B => value q B n w) A -
      c'*ShiftTrace.mean (fun B => value q' B n' w) A'| ≤ J) :
    |c*ShiftTrace.mean (fun B => estimate q B n) A -
      c'*ShiftTrace.mean (fun B => estimate q' B n') A'| ≤ (2:ℝ)^Fintype.card d*J := by
  let F (w : d → ℝ) := c*ShiftTrace.mean (fun B => value q B n w) A
  let G (w : d → ℝ) := c'*ShiftTrace.mean (fun B => value q' B n' w) A'
  have hb := all_bound (F-G) h
  rw [all_sub] at hb
  have eF : applyAll F = c*ShiftTrace.mean (fun B => estimate q B n) A := by
    unfold F
    rw [all_factor,mean_estimate q A n hI]
  have eG : applyAll G = c'*ShiftTrace.mean (fun B => estimate q' B n') A' := by
    unfold G
    rw [all_factor,mean_estimate q' A' n' hI']
  rwa [eF,eG] at hb

theorem mean_sites_compare (q q' : Finset (Grid d) → ℝ)
    {D D' : Set (d → ℝ)} (op : IsOpen D) (op' : IsOpen D')
    (bd : Bornology.IsBounded D) (bd' : Bornology.IsBounded D')
    {L L' : ℝ} (p : 0 < L) (p' : 0 < L') (n n' : ℕ) (c c' : ℝ) {J : ℝ}
    (h : ∀ w, Valid w → |c*ShiftTrace.mean (fun B => value q B n w) (sites bd L) -
      c'*ShiftTrace.mean (fun B => value q' B n' w) (sites bd' L')| ≤ J) :
    |c*ShiftTrace.mean (fun B => estimate q B n) (sites bd L) -
      c'*ShiftTrace.mean (fun B => estimate q' B n') (sites bd' L')| ≤ (2:ℝ)^Fintype.card d*J :=
  mean_compare q q' (sites bd L) (sites bd' L') n n'
    (fun w => ShiftTrace.sites_integrable op bd p (fun B => value q B n w))
    (fun w => ShiftTrace.sites_integrable op' bd' p' (fun B => value q' B n' w))
    c c' h

#print axioms integrated_sites
#print axioms pointwise_sites
#print axioms mean_sites_compare

end Lattice.CropTransfer
