module

public import Lattice.CropDensityInvariant
public import Lattice.CropLimitBox

/-!
# Subextensive lattice traces on growing rectangles
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol
open Lattice.Crystal Lattice.Symbol Lattice.Sampling
open Continuum.Renyi (entropy)
open Continuum.WidthOperator
namespace Lattice.CropDensity

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {u v α : ℝ}

/-- Each fixed displacement exits a vanishing fraction of a growing
rectangle. Parseval supplies a dominating summable kernel. -/
theorem variance_subextensive (ha : Occupation a) : CropBox.Subextensive (Surface.excess a) := by
  intro w hw
  let p := weight (coeff a)
  let f := fun (r : ℕ) (h : d → ℤ) =>
    p h * ((crossings (CropBox.rect r w) h : ℝ)/(r:ℝ)^Fintype.card d)
  let C := ∏ i, w i
  have hC : 0 ≤ C := Finset.prod_nonneg (fun i _ => (hw i).1)
  have hs : Summable (fun h => C*p h) := (parseval ha).summable.mul_left C
  have hlim (h : d → ℤ) : Tendsto (fun r => f r h) atTop (𝓝 0) := by
    simpa only [f,mul_zero] using
      (CropLimit.rect_crossing_limit w (fun i => (hw i).1) h).const_mul (p h)
  have hb : ∀ᶠ r : ℕ in atTop, ∀ h, ‖f r h‖ ≤ C*p h := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    intro h
    have pw : 0 ≤ p h := Complex.normSq_nonneg _
    have q : (crossings (CropBox.rect r w) h : ℝ) ≤ ((CropBox.rect r w).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le (CropBox.rect r w) _
    have hden : 0 < (r:ℝ)^Fintype.card d := by positivity
    have hb : (crossings (CropBox.rect r w) h:ℝ)/(r:ℝ)^Fintype.card d ≤ C := by
      apply (div_le_iff₀ hden).mpr
      exact q.trans (by rw [mul_comm]; exact CropLimit.rect_card_bound r w (fun i => (hw i).1))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg pw (by positivity)),mul_comm C]
    exact mul_le_mul_of_nonneg_left hb pw
  have h := tendsto_tsum_of_dominated_convergence hs hlim hb
  rw [tsum_zero] at h
  apply h.congr
  intro r
  change (∑' h, p h*((crossings (CropBox.rect r w) h:ℝ)/(r:ℝ)^Fintype.card d)) =
    Surface.excess a (CropBox.rect r w)/(r:ℝ)^Fintype.card d
  simp only [Surface.excess,Symbol.variance ha,p,div_eq_mul_inv,← mul_assoc,tsum_mul_right]

/-- A quadratic Taylor remainder transfers the rectangle density limit
from variance to any dominated boundary statistic. -/
theorem subextensive_of_bound {q : Finset (d → ℤ) → ℝ} (ha : Occupation a)
    {C : ℝ} (_c : 0 ≤ C) (hq : ∀ A, |q A| ≤ C*Surface.excess a A) :
    CropBox.Subextensive q := by
  intro w hw
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (by simpa only [mul_zero] using (variance_subextensive ha w hw).const_mul C)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  have p : 0 < (r:ℝ)^Fintype.card d := by positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos p,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hq _) p.le

theorem entropy_subextensive (ha : Occupation a) (hα : 0 < α)
    (hu : 0 < u) (hv : v < 1) (hr : ∀ t, a t ∈ Icc u v) :
    CropBox.Subextensive (SiteTrace.excess ha (entropy α)) := by
  obtain ⟨C,c,h⟩ := entropy_bounds ha hα hu hv hr
  exact subextensive_of_bound ha c (fun A => (h A).1)

theorem entropyM_subextensive (ha : Occupation a) (hα : 0 < α)
    (hu : 0 < u) (hv : v < 1) (hr : ∀ t, a t ∈ Icc u v) :
    CropBox.Subextensive (OuterTrace.entropyM ha hα) := by
  obtain ⟨C,c,h⟩ := entropy_bounds ha hα hu hv hr
  exact subextensive_of_bound ha c (fun A => (h A).2)

end Lattice.CropDensity
