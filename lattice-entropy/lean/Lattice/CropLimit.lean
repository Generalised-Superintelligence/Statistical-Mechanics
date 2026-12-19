module

public import Lattice.CropLimitCore
public import Lattice.CropLimitBox

/-!
# Recovery of a subextensive invariant statistic from rectangular crops

The full-anchor contribution approaches the volume of the crop times
the statistic. Its boundary error is controlled by finitely many
crossing counts, each negligible after volume normalization.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical BigOperators
open Lattice.Crystal Lattice.CropBox Lattice.Pattern
open Continuum.WidthOperator
namespace Lattice.CropLimit

variable {d : Type*} [Fintype d]

theorem crop_value_limit {q : Finset (Grid d) → ℝ} (q0 : q ∅ = 0)
    (inv : Invariant q) (A : Finset (Grid d)) (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Tendsto (fun r : ℕ => (∑' m, q (pattern (rect r w) id A m))/(r:ℝ)^Fintype.card d)
      atTop (𝓝 ((∏ i, w i)*q A)) := by
  let f := fun r : ℕ => (∑' m, q (pattern (rect r w) id A m))/(r:ℝ)^Fintype.card d
  let g := fun r : ℕ => ((rect r w).card:ℝ)/(r:ℝ)^Fintype.card d * q A
  have hg : Tendsto g atTop (𝓝 ((∏ i,w i)*q A)) := (rect_card_limit w hw).mul_const (q A)
  have he : Tendsto (fun r => f r-g r) atTop (𝓝 0) := by
    let a0 : Grid d := 0
    have hs : Tendsto (fun r : ℕ => ∑ a ∈ A,
        (crossings (rect r w) (a-a0):ℝ)/(r:ℝ)^Fintype.card d) atTop (𝓝 0) := by
      simpa only [sum_const_zero] using
        tendsto_finsetSum A (fun a _ => rect_crossing_limit w hw (a-a0))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (by simpa only [mul_zero] using hs.const_mul (4*bound q A))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    have hp : 0 < (r:ℝ)^Fintype.card d := by positivity
    simp only [f,g,Real.norm_eq_abs]
    rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hp,← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (crop_error q0 inv (rect r w) A a0) hp.le
  have h := he.add hg
  rw [zero_add] at h
  exact h.congr fun r => sub_add_cancel (f r) (g r)

theorem value_limit {q : Finset (Grid d) → ℝ} (q0 : q ∅ = 0)
    (inv : Invariant q) (sub : Subextensive q) (A : Finset (Grid d))
    (w : d → ℝ) (hw : Valid w) :
    Tendsto (fun r : ℕ => value q A r w) atTop (𝓝 ((∏ i, w i)*q A)) := by
  have h := (crop_value_limit q0 inv A w (fun i => (hw i).1)).sub
    ((sub w hw).const_mul (A.card:ℝ))
  rw [mul_zero,sub_zero] at h
  apply h.congr
  intro r
  rw [value,score_eq q q0,sub_div,mul_div_assoc]

theorem estimate_limit {q : Finset (Grid d) → ℝ} (q0 : q ∅ = 0)
    (inv : Invariant q) (sub : Subextensive q) (A : Finset (Grid d)) :
    Tendsto (estimate q A) atTop (𝓝 (q A)) := by
  have h := all_limit (F:=fun w : d → ℝ => (∏ i,w i)*q A)
    (B:=fun r : ℕ => value q A r) (value_limit q0 inv sub A)
  rw [volume] at h
  exact h

#print axioms estimate_limit

end Lattice.CropLimit
