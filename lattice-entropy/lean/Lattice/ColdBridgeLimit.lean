module

public import Lattice.ColdBridgeTrace

/-! Comparison of coarse and fine padded higher cumulants in shift mean. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology UnitAddTorus
open Lattice.Symbol Lattice.Atoms Lattice.Rescale Lattice.Crystal Lattice.ConvexSample
namespace Lattice.ColdBridge

variable {d ι : Type*} [Fintype d] [Fintype ι] {D : Set (d → ℝ)}
  {a : UnitAddTorus d → ℝ} {r : ℝ}

theorem coarse_integrable (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) {L : ℝ} (hp : 0 < L)
    (hι : 0 < Fintype.card ι) :
    IntegrableOn (fun θ => operatorCumulant ι (factorOp b p ha j)
      (ColdPad.frame b p (sites bnd L θ) θ)) unitCell := by
  apply (matrixCumulant_integrable (ι:=ι) op bnd hp (ColdSymbol.smoothed b p a j)).congr_fun _
    ShiftTrace.cell_measurable
  intro θ _
  exact (coarse_eq b p ha j _ θ hι).symm

theorem fine_integrable (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) {L : ℝ} (hp : 0 < L) {N : ℕ} (hN : 0 < N)
    (hι : 0 < Fintype.card ι) :
    IntegrableOn (fun θ => operatorCumulant ι (factorOp b p ha j)
      (ColdRefine.refined b p bnd L N θ)) unitCell := by
  apply (matrixCumulant_integrable (ι:=ι) op bnd (L := (N:ℝ)*L) (by positivity)
    (ColdSymbol.refine b N (ColdSymbol.smoothed b p a j))).congr_fun _
    ShiftTrace.cell_measurable
  intro θ hθ
  exact (fine_eq b p ha j bnd L hN θ hθ hι).symm

theorem difference_integrable (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) {L : ℝ} (hp : 0 < L) {N : ℕ} (hN : 0 < N)
    (hι : 0 < Fintype.card ι) :
    IntegrableOn (fun θ => operatorDifference ι (factorOp b p ha j)
      (ColdPad.frame b p (sites bnd L θ) θ) (ColdRefine.refined b p bnd L N θ)) unitCell := by
  have h := (coarse_integrable b p ha j op bnd hp hι).sub
    (fine_integrable b p ha j op bnd hp hN hι)
  simpa only [operatorDifference_eq,Pi.sub_def] using h

theorem higher_of_moments (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    {N : ℕ} (hN : 0 < N) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) (hι : 3 ≤ Fintype.card ι)
    (hc : Summable (fun h => (1+‖vec h‖)*‖coeff (ColdSymbol.smoothed b p a j) h‖))
    (hf : Summable (fun h => (1+‖vec h‖)*
      ‖coeff (ColdSymbol.refine b N (ColdSymbol.smoothed b p a j)) h‖)) :
    Tendsto (fun L : ℝ => (areaInv d L:ℂ) * ∫ θ in unitCell,
      operatorDifference ι (factorOp b p ha j) (ColdPad.frame b p (sites bnd L θ) θ)
        (ColdRefine.refined b p bnd L N θ)) atTop (𝓝 0) := by
  let a₀ := ColdSymbol.smoothed b p a j
  let a₁ := ColdSymbol.refine b N a₀
  have hcoarse := matrix_higher (ColdSymbol.smoothed_occupation b p ha j) hc hι op bnd smooth
  have hfine := matrix_higher_scaled (ColdSymbol.refine_occupation b N
    (ColdSymbol.smoothed_occupation b p ha j)) hf hι op bnd smooth (N:=(N:ℝ)) (by positivity)
  have h := hcoarse.sub hfine
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hp
  change (areaInv d L:ℂ) * (∫ θ in unitCell, matrixCumulant ι a₀ (sites bnd L θ)) -
      (areaInv d L:ℂ) * (∫ θ in unitCell, matrixCumulant ι a₁ (sites bnd ((N:ℝ)*L) θ)) = _
  rw [← mul_sub,← integral_sub (matrixCumulant_integrable op bnd hp a₀)
    (matrixCumulant_integrable op bnd (show 0 < (N:ℝ)*L by positivity) a₁)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with θ hθ
  exact (difference_eq b p ha j bnd L hN θ hθ (by omega)).symm

#print axioms difference_integrable
#print axioms higher_of_moments

end Lattice.ColdBridge
