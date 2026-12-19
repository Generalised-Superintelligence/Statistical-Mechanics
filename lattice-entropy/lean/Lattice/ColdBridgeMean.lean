module

public import Lattice.ColdMean

/-! Higher-cumulant means at a fixed rescaled lattice spacing. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology
open Continuum.BlockRotation Lattice.ColdCumulant
open Lattice.Symbol Lattice.Atoms Lattice.Rescale Lattice.Crystal Lattice.ConvexSample
namespace Lattice.ColdBridge

variable {d ι : Type*} [Fintype d] [Fintype ι] {D : Set (d → ℝ)}
  {a : UnitAddTorus d → ℝ}

def matrixCumulant (ι : Type*) [Fintype ι] (a : UnitAddTorus d → ℝ)
    (A : Finset (d → ℤ)) : ℂ :=
  ∑ l ∈ partitions (Finset.univ : Finset ι), (coefficient l:ℂ) *
    Matrix.trace ((l.map fun b => compression (coeff (fun t => a t ^ b.card)) A).prod)

/-- Every complex statistic of a bounded finite sample is shift integrable. -/
theorem sites_integrable_complex (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) (q : Finset (d → ℤ) → ℂ) :
    IntegrableOn (fun θ => q (sites bnd L θ)) unitCell := by
  let A := sites bnd L
  have hr : IntegrableOn (fun θ => (q (A θ)).re) unitCell :=
    ShiftTrace.sites_integrable op bnd p (fun S => (q S).re)
  have hi : IntegrableOn (fun θ => (q (A θ)).im) unitCell :=
    ShiftTrace.sites_integrable op bnd p (fun S => (q S).im)
  have hi' : IntegrableOn (fun θ => ((q (A θ)).im:ℂ)*Complex.I) unitCell :=
    (hi.ofReal (𝕜:=ℂ)).mul_const _
  have h := (hr.ofReal (𝕜:=ℂ)).add hi'
  apply h.congr_fun _ ShiftTrace.cell_measurable
  intro θ _
  exact Complex.re_add_im (q (A θ))

theorem matrixCumulant_integrable (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) (a : UnitAddTorus d → ℝ) :
    IntegrableOn (fun θ => matrixCumulant ι a (sites bnd L θ)) unitCell :=
  sites_integrable_complex op bnd p (matrixCumulant ι a)

theorem scale_area {L N : ℝ} (p : 0 < L) (hN : 0 < N) :
    areaInv d L = (N ^ Fintype.card d / N) * areaInv d (N*L) := by
  unfold areaInv
  rw [mul_pow]
  field_simp

theorem matrix_higher (ha : Occupation a)
    (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖))
    (hι : 3 ≤ Fintype.card ι) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    Tendsto (fun L : ℝ => (areaInv d L:ℂ) *
      ∫ θ in unitCell, matrixCumulant ι a (sites bnd L θ)) atTop (𝓝 0) :=
  ColdMean.higher ha hc hι op bnd smooth

/-- Replacing the lattice dilation by a fixed positive multiple does not
change vanishing of an area-normalized higher cumulant. -/
theorem matrix_higher_scaled (ha : Occupation a)
    (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖))
    (hι : 3 ≤ Fintype.card ι) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) {N : ℝ} (hN : 0 < N) :
    Tendsto (fun L : ℝ => (areaInv d L:ℂ) *
      ∫ θ in unitCell, matrixCumulant ι a (sites bnd (N*L) θ)) atTop (𝓝 0) := by
  have s : Tendsto (fun L : ℝ => N*L) atTop atTop := tendsto_id.const_mul_atTop hN
  have h := ((matrix_higher ha hc hι op bnd smooth).comp s).const_mul
    ((N^Fintype.card d/N : ℝ):ℂ)
  simp only [Function.comp_def,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  rw [← mul_assoc,← Complex.ofReal_mul,← scale_area p hN]

#print axioms matrix_higher_scaled

end Lattice.ColdBridge
