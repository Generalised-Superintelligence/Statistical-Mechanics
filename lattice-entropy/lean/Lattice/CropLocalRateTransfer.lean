module

public import Lattice.CropLocalRateCore

/-! Normalizing score estimates and transferring them through
the finite differences, including the area normalization. -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
open Lattice.Pattern Lattice.CropBox
open Continuum.WidthOperator
namespace Lattice.CropLocalRate

variable {d : Type*} [Fintype d]
variable {q : Finset (Grid d) → ℝ} {U V : ℝ}
variable {n : ℕ} {w : d → ℝ} {z : ℝ}

theorem width_drift (A A' : (d → ℝ) → Finset (Grid d)) (c c' : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hn : 1 ≤ n) (hw : Valid w) (hz : 0 < z)
    (h : |c*ShiftTrace.mean (score q (rect n w) id) A -
      c'*ShiftTrace.mean (score q (rect n w) id) A'| ≤
        U*(V*(rect n w).card)*(((rect n w).card:ℝ)+1)^2*(radius d n)^2/z) :
    |c*ShiftTrace.mean (fun B => value q B n w) A -
      c'*ShiftTrace.mean (fun B => value q B n w) A'| ≤
        price d U V*(n:ℝ)^(3*Fintype.card d+2:ℕ)/z := by
  rw [mean_value,mean_value]
  have hn' : (0:ℝ) ≤ (n:ℝ)^Fintype.card d := by positivity
  have he : c*(ShiftTrace.mean (score q (rect n w) id) A/(n:ℝ)^Fintype.card d) -
      c'*(ShiftTrace.mean (score q (rect n w) id) A'/(n:ℝ)^Fintype.card d) =
      (c*ShiftTrace.mean (score q (rect n w) id) A -
        c'*ShiftTrace.mean (score q (rect n w) id) A')/(n:ℝ)^Fintype.card d := by ring
  rw [he,abs_div,abs_of_nonneg hn']
  exact (div_le_div_of_nonneg_right h hn').trans (normalized_price hU hV hn hw hz)

theorem deviation_width_eq (A : (d → ℝ) → Finset (Grid d)) (c : ℝ) (θ : d → ℝ) :
    |c*(value q (A θ) n w-ShiftTrace.mean (fun B => value q B n w) A)| =
      |c*(score q (rect n w) id (A θ)-ShiftTrace.mean (score q (rect n w) id) A)|/
        (n:ℝ)^Fintype.card d := by
  rw [mean_value,value]
  have he : c*(score q (rect n w) id (A θ)/(n:ℝ)^Fintype.card d-
      ShiftTrace.mean (score q (rect n w) id) A/(n:ℝ)^Fintype.card d) =
      c*(score q (rect n w) id (A θ)-ShiftTrace.mean (score q (rect n w) id) A)/
        (n:ℝ)^Fintype.card d := by ring
  rw [he,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ)^Fintype.card d by positivity)]

theorem width_integrated (A : (d → ℝ) → Finset (Grid d)) (c : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hn : 1 ≤ n) (hw : Valid w) (hz : 0 < z)
    (h : (∫ θ in unitCell, |c*(score q (rect n w) id (A θ) -
      ShiftTrace.mean (score q (rect n w) id) A)|) ≤
        U*(V*(rect n w).card)*(((rect n w).card:ℝ)+1)^2*(radius d n)^2/z) :
    (∫ θ in unitCell, |c*(value q (A θ) n w -
      ShiftTrace.mean (fun B => value q B n w) A)|) ≤
        price d U V*(n:ℝ)^(3*Fintype.card d+2:ℕ)/z := by
  simp_rw [deviation_width_eq A c]
  rw [integral_div]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (normalized_price hU hV hn hw hz)

theorem width_pointwise (A : (d → ℝ) → Finset (Grid d)) (c : ℝ) (θ : d → ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hn : 1 ≤ n) (hw : Valid w) (hz : 0 < z)
    (h : |c*(score q (rect n w) id (A θ) -
      ShiftTrace.mean (score q (rect n w) id) A)| ≤
        U*(V*(rect n w).card)*(((rect n w).card:ℝ)+1)^2*(radius d n)^2/z) :
    |c*(value q (A θ) n w - ShiftTrace.mean (fun B => value q B n w) A)| ≤
      price d U V*(n:ℝ)^(3*Fintype.card d+2:ℕ)/z := by
  rw [deviation_width_eq A c θ]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (normalized_price hU hV hn hw hz)

theorem scaled_pointwise (q : Finset (Grid d) → ℝ)
    (A : (d → ℝ) → Finset (Grid d)) (n : ℕ)
    (hI : ∀ w, IntegrableOn (fun θ => value q (A θ) n w) unitCell)
    (c : ℝ) (θ : d → ℝ) {J : ℝ}
    (h : ∀ w, Valid w → |c*(value q (A θ) n w-
      ShiftTrace.mean (fun B => value q B n w) A)| ≤ J) :
    |c*(estimate q (A θ) n-ShiftTrace.mean (fun B => estimate q B n) A)| ≤
      (2:ℝ)^Fintype.card d*J := by
  have h' := CropTransfer.all_bound (fun w => c*(value q (A θ) n w-
    ShiftTrace.mean (fun B => value q B n w) A)) h
  rwa [CropTransfer.all_factor,CropTransfer.deviation_all q A n hI] at h'

theorem scaled_integrated (q : Finset (Grid d) → ℝ)
    (A : (d → ℝ) → Finset (Grid d)) (n : ℕ)
    (hI : ∀ w, IntegrableOn (fun θ => value q (A θ) n w) unitCell)
    (c : ℝ) {J : ℝ}
    (h : ∀ w, Valid w → (∫ θ in unitCell, |c*(value q (A θ) n w-
      ShiftTrace.mean (fun B => value q B n w) A)|) ≤ J) :
    (∫ θ in unitCell, |c*(estimate q (A θ) n-
      ShiftTrace.mean (fun B => estimate q B n) A)|) ≤ (2:ℝ)^Fintype.card d*J := by
  let F (θ w : d → ℝ) := c*(value q (A θ) n w-ShiftTrace.mean (fun B => value q B n w) A)
  have hF (w : d → ℝ) : IntegrableOn (fun θ => F θ w) unitCell := by
    have hc : IntegrableOn (fun _ : d → ℝ => ShiftTrace.mean (fun B => value q B n w) A) unitCell :=
      integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
    exact ((hI w).sub hc).const_mul c
  have h' := CropTransfer.all_l1 (μ := volume.restrict unitCell) F hF h
  simpa only [F,CropTransfer.all_factor,CropTransfer.deviation_all q A n hI] using h'

#print axioms scaled_integrated
end Lattice.CropLocalRate
