module

public import Lattice.ColdBasisCore
public import Lattice.LayerTransfer

/-! Uniform trace estimates survive averaging over the unit cell. -/

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter Topology MeasureTheory
open Continuum.CutTrace (Represents)
open Lattice.Symbol Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
namespace Lattice.ColdBasis

universe u
variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Set (UnitAddTorus d)}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem delta_pair_bound (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) {L : ℝ} (p : 0 < L) (f g : ℝ → ℝ) {C : ℝ}
    (bound : ∀ θ ∈ unitCell, |areaInv d L*((SiteTrace.trace (sea m) f (sites bnd L θ)-G L f) -
      (SiteTrace.trace (sea m) g (sites bnd L θ)-G L g))| ≤ C) :
    |delta bnd m G f L-delta bnd m G g L| ≤ C := by
  rw [delta_integral op bnd m G f p,delta_integral op bnd m G g p,
    ← integral_sub (delta_integrable op bnd m G f p) (delta_integrable op bnd m G g p),← Real.norm_eq_abs]
  have hC : IntegrableOn (fun _ : d → ℝ => C) unitCell :=
    integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
  refine (norm_integral_le_of_norm_le hC ?_).trans_eq (ShiftTrace.cell_const C)
  filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with θ hθ
  rw [Real.norm_eq_abs,← mul_sub]
  exact bound θ hθ

theorem delta_bound (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) {L : ℝ} (p : 0 < L) (f : ℝ → ℝ) {C : ℝ}
    (bound : ∀ θ ∈ unitCell, |areaInv d L*(SiteTrace.trace (sea m) f (sites bnd L θ)-G L f)| ≤ C) :
    |delta bnd m G f L| ≤ C := by
  rw [delta_integral op bnd m G f p,← Real.norm_eq_abs]
  have hC : IntegrableOn (fun _ : d → ℝ => C) unitCell :=
    integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
  refine (norm_integral_le_of_norm_le hC ?_).trans_eq (ShiftTrace.cell_const C)
  filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with θ hθ
  rw [Real.norm_eq_abs]
  exact bound θ hθ

theorem areaInv_positive {L : ℝ} (p : 0 < L) : 0 < areaInv d L := by unfold areaInv; positivity

theorem variance_bound (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) {L q M : ℝ} (p : 0 < L) (hq : q ∈ Ioo (0:ℝ) 1)
    (h : ∀ θ ∈ unitCell, ∃ A B : H →L[ℂ] H,
      Represents A (fun f => SiteTrace.trace (sea m) f (sites bnd L θ)) ∧
      Represents B (G L) ∧ Continuum.RankBound.Cost (A-B) q (M/areaInv d L)) :
    |delta bnd m G LayerTransfer.variance L| ≤ 2*M := by
  apply delta_bound op bnd m G p
  intro θ hθ
  obtain ⟨A,B,hA,hB,hcost⟩ := h θ hθ
  have e := Continuum.VarianceBudget.difference hA hB hq.1 hq.2.le hcost (1:ℝ)
  simp only [one_mul,abs_one,Pi.sub_apply] at e
  change |SiteTrace.trace (sea m) LayerTransfer.variance (sites bnd L θ)-G L LayerTransfer.variance| ≤ _ at e
  rw [abs_mul,abs_of_pos (areaInv_positive (d := d) p)]
  exact (mul_le_mul_of_nonneg_left e (areaInv_positive (d := d) p).le).trans_eq (by
    field_simp [(areaInv_positive (d := d) p).ne'])

end Lattice.ColdBasis
