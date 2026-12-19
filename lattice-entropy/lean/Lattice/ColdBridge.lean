module

public import Lattice.ColdBridgeLimit
public import Lattice.ColdSymbolDecay

/-! Vanishing shift-mean higher-cumulant difference for every fixed
smoothed padded symbol and every finite refinement. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology UnitAddTorus
open Continuum.BlockRotation Lattice.ColdCumulant
open Lattice.Symbol Lattice.Atoms Lattice.Rescale Lattice.Crystal Lattice.ConvexSample
open Lattice.ColdTelescope Lattice.LatticeFourier
namespace Lattice.ColdBridge

variable {d ι : Type*} [Fintype d] [Fintype ι] {D : Set (d → ℝ)}
  {a : UnitAddTorus d → ℝ} {r : ℝ}

theorem higher (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    {N : ℕ} (hN : 0 < N) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) (hι : 3 ≤ Fintype.card ι) :
    Tendsto (fun L : ℝ => (areaInv d L:ℂ) * ∫ θ in unitCell,
      operatorDifference ι (factorOp b p ha j) (ColdPad.frame b p (sites bnd L θ) θ)
        (ColdRefine.refined b p bnd L N θ)) atTop (𝓝 0) :=
  higher_of_moments b p ha j hN op bnd smooth hι
    (ColdSymbol.smoothed_summable b p ha j)
    (ColdSymbol.refined_summable b p ha j N hN)

/-- The exact higher-cumulant difference in the padded common
frequency-space representation, at order n+3. -/
theorem higher_difference (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j n : ℕ)
    {N : ℕ} (hN : 0 < N) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    Tendsto (fun L : ℝ => (areaInv d L:ℂ) * ∫ θ in unitCell,
      ∑ l ∈ partitions (Finset.univ : Finset (Fin (n+3))), (coefficient l:ℂ) *
        (tr (word (fun k => multiplier (ColdSymbol.factor_occupation b p ha j k))
          (ColdPad.frame b p (sites bnd L θ) θ) (l.map fun b => b.card)) -
        tr (word (fun k => multiplier (ColdSymbol.factor_occupation b p ha j k))
          (ColdRefine.refined b p bnd L N θ) (l.map fun b => b.card)))) atTop (𝓝 0) := by
  have hd : instDecidableEqFin (n+3) = Classical.decEq (Fin (n+3)) := Subsingleton.elim _ _
  rw [hd]
  have hop : factorOp b p ha j = (fun k => multiplier (ColdSymbol.factor_occupation b p ha j k)) := rfl
  rw [← hop]
  simpa only [operatorDifference] using
    higher (ι:=Fin (n+3)) b p ha j hN op bnd smooth (by simp)

theorem higher_difference_integrable (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j n : ℕ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) {L : ℝ} (hp : 0 < L) {N : ℕ} (hN : 0 < N) :
    IntegrableOn (fun θ =>
      ∑ l ∈ partitions (Finset.univ : Finset (Fin (n+3))), (coefficient l:ℂ) *
        (tr (word (fun k => multiplier (ColdSymbol.factor_occupation b p ha j k))
          (ColdPad.frame b p (sites bnd L θ) θ) (l.map fun b => b.card)) -
        tr (word (fun k => multiplier (ColdSymbol.factor_occupation b p ha j k))
          (ColdRefine.refined b p bnd L N θ) (l.map fun b => b.card)))) unitCell := by
  have hd : instDecidableEqFin (n+3) = Classical.decEq (Fin (n+3)) := Subsingleton.elim _ _
  rw [hd]
  have hop : factorOp b p ha j = (fun k => multiplier (ColdSymbol.factor_occupation b p ha j k)) := rfl
  rw [← hop]
  simpa only [operatorDifference] using
    difference_integrable (ι:=Fin (n+3)) b p ha j op bnd hp hN (by simp)

#print axioms higher_difference
#print axioms higher_difference_integrable

end Lattice.ColdBridge
