module

public import Lattice.ColdMeanTrace
public import Lattice.ColdMeanFourier
public import Lattice.Rescale

/-! Exact area-normalized shift mean in terms of signed geometric losses. -/
@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology
open Continuum.BlockRotation Lattice.ColdCumulant
open Lattice.Crystal Lattice.ConvexSample Lattice.Symbol Lattice.Rescale
namespace Lattice.ColdMean

variable {d ι : Type*} [Fintype d] [Fintype ι] {D : Set (d → ℝ)}
  {a : UnitAddTorus d → ℝ}

def response (bnd : Bornology.IsBounded D) (L : ℝ) (z : ι → (d → ℤ)) : ℝ :=
  -(areaInv d L * ∫ θ in unitCell, signedLoss (sites bnd L θ) z)

omit [Fintype ι] in
theorem matrixProduct_coeff (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (A : Finset (d → ℤ)) (l : List (Finset ι)) :
    ColdWalk.matrixProduct (coeff a) A l =
      (l.map fun b => compression (coeff (fun t => a t ^ b.card)) A).prod := by
  unfold ColdWalk.matrixProduct
  simp only [power_coeff ha hc]
  have hd : (fun a b : d → ℤ => Fintype.decidablePiFintype a b) = Classical.decEq _ := Subsingleton.elim _ _
  rw [hd]

theorem normalized_trace_eq (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (hι : 2 ≤ Fintype.card ι) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) :
    (areaInv d L:ℂ) * ∫ θ in unitCell, ∑ l ∈ partitions (Finset.univ : Finset ι),
      (coefficient l:ℂ) * Matrix.trace
        ((l.map fun b => compression (coeff (fun t => a t ^ b.card)) (sites bnd L θ)).prod) =
      ∑' z : ι → (d → ℤ), if (∑ i, z i) = 0 then ColdWalk.mass (coeff a) z * (response bnd L z:ℂ) else 0 := by
  simp_rw [← matrixProduct_coeff ha hc,signed_trace hc _ hι]
  rw [integrate_mass_count op bnd p (closedMass (coeff a)) (closedMass_summable hc)
    (fun A z => -signedLoss A z) (fun A z => by rw [abs_neg]; exact signedLoss_bound A z)]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  rw [integral_complex_ofReal,integral_neg,Complex.ofReal_neg]
  unfold closedMass response
  by_cases hz : (∑ i, z i) = 0
  · simp only [ite_eq_left hz,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  · simp [hz]

#print axioms normalized_trace_eq

end Lattice.ColdMean
