module

public import Lattice.EntropySampling

/-!
# Centered shift statistics and mean absolute error

A finite-sample statistic has an integrable shift mean. Its normalized
centered error has integral zero, so a uniform one-sided bound controls
its absolute integral. A prescribed constant target differs from that
mean by a scalar, which supplies the corresponding two-sided bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms Lattice.Symbol
open Lattice.SamplingFloor (error)
open Lattice.ShiftTrace (mean)
namespace Lattice.EntropyAbsolute

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

private theorem cell_integrable (c : ℝ) :
    IntegrableOn (fun _ : d → ℝ => c) unitCell :=
  integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)

theorem error_integrable (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 1 ≤ L) (q : Finset (d → ℤ) → ℝ) :
    IntegrableOn (error q bnd L) unitCell :=
  ((ShiftTrace.sites_integrable op bnd (zero_lt_one.trans_le p) q).sub
    (cell_integrable (mean q (sites bnd L)))).const_mul _

theorem error_mean_zero (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 1 ≤ L) (q : Finset (d → ℤ) → ℝ) :
    (∫ θ in unitCell, error q bnd L θ) = 0 := by
  have i := ShiftTrace.sites_integrable op bnd (zero_lt_one.trans_le p) q
  unfold error
  rw [integral_const_mul,integral_sub i (cell_integrable _),ShiftTrace.cell_const,
    mean,sub_self,mul_zero]

/-- Zero mean turns a uniform lower bound into an absolute error estimate. -/
theorem mean_abs_from_lower (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L E : ℝ} (p : 1 ≤ L) (hE : 0 ≤ E) (q : Finset (d → ℤ) → ℝ)
    (lower : ∀ θ ∈ unitCell, -E ≤ error q bnd L θ) :
    (∫ θ in unitCell, |error q bnd L θ|) ≤ 2*E := by
  have i := error_integrable op bnd p q
  have j : IntegrableOn (fun θ => error q bnd L θ + 2*E) unitCell :=
    i.add (cell_integrable _)
  have bound : ∀ᵐ θ ∂volume.restrict unitCell,
      |error q bnd L θ| ≤ error q bnd L θ + 2*E := by
    filter_upwards [ae_restrict_mem (ShiftTrace.cell_measurable (d := d))] with θ hθ
    rw [abs_le]
    constructor <;> linarith only [hE,lower θ hθ]
  calc
    _ ≤ ∫ θ in unitCell, error q bnd L θ + 2*E :=
      integral_mono_ae i.abs j bound
    _ = _ := by
      rw [integral_add i (cell_integrable _),error_mean_zero op bnd p q,
        ShiftTrace.cell_const,zero_add]

/-- The absolute integral against a deterministic target sits between
the absolute signed bias and that bias plus the centered absolute error. -/
theorem target_comparison (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 1 ≤ L) (q : Finset (d → ℤ) → ℝ) (P : ℝ) :
    |areaInv d L*mean q (sites bnd L)-P| ≤
      (∫ θ in unitCell, |areaInv d L*q (sites bnd L θ)-P|) ∧
    (∫ θ in unitCell, |areaInv d L*q (sites bnd L θ)-P|) ≤
      (∫ θ in unitCell, |error q bnd L θ|) + |areaInv d L*mean q (sites bnd L)-P| := by
  let c := areaInv d L*mean q (sites bnd L)-P
  let f := fun θ => areaInv d L*q (sites bnd L θ)-P
  let g := error q bnd L
  have i := ShiftTrace.sites_integrable op bnd (zero_lt_one.trans_le p) q
  have fi : IntegrableOn f unitCell := (i.const_mul _).sub (cell_integrable _)
  have gi : IntegrableOn g unitCell := error_integrable op bnd p q
  have integral_f : (∫ θ in unitCell, f θ) = c := by
    unfold f c
    rw [integral_sub (i.const_mul _) (cell_integrable _),integral_const_mul,ShiftTrace.cell_const,mean]
  have eq (θ : d → ℝ) : f θ = g θ+c := by
    unfold f g c error
    ring
  change |c| ≤ (∫ θ in unitCell, |f θ|) ∧
    (∫ θ in unitCell, |f θ|) ≤ (∫ θ in unitCell, |g θ|)+|c|
  constructor
  · rw [← integral_f,← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict unitCell) f)
  · calc
      _ ≤ ∫ θ in unitCell, |g θ|+|c| :=
        integral_mono fi.abs (gi.abs.add (cell_integrable _)) (fun θ => by
          rw [eq θ]
          exact abs_add_le _ _)
      _ = _ := by
        rw [integral_add gi.abs (cell_integrable _),ShiftTrace.cell_const]

#print axioms error_integrable
#print axioms error_mean_zero
#print axioms mean_abs_from_lower
#print axioms target_comparison

end Lattice.EntropyAbsolute
