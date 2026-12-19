module

public import Lattice.CrossPolyCounts
public import Lattice.ColdMean

/-! Vanishing higher averaged cumulants for polyhedral windows. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology
open Continuum.BlockRotation Lattice.ColdCumulant
open Lattice.Crystal Lattice.ConvexSample Lattice.Symbol Lattice.Rescale Lattice.Atoms
open Lattice.SamplingPoly Lattice.ColdMean
namespace Lattice.CrossPoly
variable {d ι : Type*} [Fintype d] [Fintype ι] {D : Set (d → ℝ)}
  {a : UnitAddTorus d → ℝ}

theorem response_limit (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D) (C : Cover (region D)) (z : ι → (d → ℤ))
    (closed : ∑ i, z i = 0) (hι : 3 ≤ Fintype.card ι) :
    Tendsto (fun L : ℝ => response bnd L z) atTop (𝓝 0) := by
  have h := (loss_cancellation op bnd regular C z closed hι).neg
  rw [neg_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  exact (ColdMean.response_eq op bnd p z).symm

theorem response_domination (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L in atTop, ∀ z : ι → (d → ℤ),
      |response bnd L z| ≤ C*∑ i, ‖vec (z i)‖ := by
  obtain ⟨C,hC,H⟩ := count_domination (ι:=ι) op bnd flat
  refine ⟨lossBound ι * C,mul_nonneg (lossBound_nonneg ι) hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hp
  intro z
  rw [ColdMean.response_eq op bnd (zero_lt_one.trans_le hp) z,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold lossBound
  rw [mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (H z l hl L hp).1 (abs_nonneg _)

/-- No smoothness of the symbol is needed beyond measurability, the
occupation bounds, and the first moment of the Fourier coefficients. -/
theorem higher (ha : Occupation a)
    (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖))
    (hι : 3 ≤ Fintype.card ι) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D) (C : Cover (region D)) :
    Tendsto (fun L : ℝ => (areaInv d L:ℂ) * ∫ θ in unitCell,
      ∑ l ∈ partitions (Finset.univ : Finset ι), (coefficient l:ℂ) * Matrix.trace
        ((l.map fun b => compression (coeff (fun t => a t ^ b.card)) (sites bnd L θ)).prod))
      atTop (𝓝 0) := by
  obtain ⟨K,hK,H⟩ := response_domination (ι:=ι) op bnd (show FlatBoundary (region D) from ⟨C.F,C.unit,fun x hx => C.contains x hx⟩)
  have h := weighted_tendsto (ι:=ι) (w:=fun h => ‖vec h‖)
    (fun _ => norm_nonneg _) hc hK
    (fun z closed => response_limit op bnd regular C z closed hι)
    (H.mono (fun L h z _ => h z))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  have e (z : ι → d → ℤ) :
      @ite ℂ ((∑ i, z i) = 0) (Classical.propDecidable _) (ColdWalk.mass (coeff a) z * (response bnd L z:ℂ)) 0 =
      @ite ℂ ((∑ i, z i) = 0) (Fintype.decidablePiFintype _ _) (ColdWalk.mass (coeff a) z * (response bnd L z:ℂ)) 0 := by
    by_cases hz : (∑ i, z i) = 0 <;> simp [hz]
  exact (tsum_congr e).trans (normalized_trace_eq (ι:=ι) ha
    (summable_coeff_norm (fun _ => norm_nonneg _) hc) (by omega) op bnd p).symm

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.higher
