module

public import Lattice.CrossPolyModels
public import Lattice.ColdLoss
public import Lattice.WarmGainCount

/-!
# Finite-walk geometry for regular-open polyhedral lattice windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators Pointwise InnerProductSpace
open Continuum.BlockRotation
open Continuum.Directions (Sphere)
open Lattice.Rescale Lattice.Atoms
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d ι : Type*} [Fintype d] {U : Set (d → ℝ)}

theorem loss_individual_limit (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure (region U)) = region U) (C : Cover (region U))
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    Tendsto (fun L : ℝ => areaInv d L * ColdLoss.avgLoss bnd L z l) atTop
      (𝓝 (∫ u, MultiLoss.peak (ColdLoss.vectors z l) u ∂area C)) := by
  have t : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0:ℝ)).mono (fun L p => inv_pos.mpr p)⟩
  have h := loss_first_variation C (Atoms.opened o) (Atoms.bounded bnd) regular (ColdLoss.vectors z l)
  refine (h.comp t).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  simp only [Function.comp_apply]
  exact (ColdLoss.normalized o bnd p z l).symm

theorem gain_individual_limit (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure (region U)) = region U) (C : Cover (region U))
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    Tendsto (fun L : ℝ => areaInv d L * WarmGainCount.avgGain bnd L z l) atTop
      (𝓝 (∫ u, MultiLoss.peak ((ColdLoss.vectors z l).image Neg.neg) u ∂area C)) := by
  have t : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0:ℝ)).mono (fun L p => inv_pos.mpr p)⟩
  have h := gain_first_variation C (Atoms.opened o) (Atoms.bounded bnd) regular (ColdLoss.vectors z l)
  refine (h.comp t).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  simp only [Function.comp_apply]
  exact (WarmGainCount.normalized o bnd p z l).symm

variable [Fintype ι] [DecidableEq ι]

theorem surface_cancel (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (C : Cover (region U)) (z : ι → (d → ℤ)) (closed : ∑ i, z i = 0) (n : 3 ≤ Fintype.card ι) :
    ∑ l ∈ partitions (Finset.univ : Finset ι),
      ColdCumulant.coefficient l * (∫ u, MultiLoss.peak (ColdLoss.vectors z l) u ∂area C) = 0 := by
  let := area_finite C (Atoms.opened o) (Atoms.bounded bnd)
  have I (l : List (Finset ι)) : Integrable (MultiLoss.peak (ColdLoss.vectors z l)) (area C) :=
    (MultiLoss.peak_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (partitions (Finset.univ : Finset ι))
    (fun l _ => (I l).const_mul (ColdCumulant.coefficient l))]
  have e (u : Sphere (EuclideanSpace ℝ d)) :
      (∑ l ∈ partitions (Finset.univ : Finset ι),
        ColdCumulant.coefficient l * MultiLoss.peak (ColdLoss.vectors z l) u) = 0 := by
    simp_rw [ColdLoss.peak_eq]
    apply ColdCumulant.cancel
    · rw [← map_sum,closed,map_zero]
    simpa using n
  simp_rw [e,integral_zero]

theorem loss_cancellation (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure (region U)) = region U) (C : Cover (region U))
    (z : ι → (d → ℤ)) (closed : ∑ i, z i = 0) (n : 3 ≤ Fintype.card ι) :
    Tendsto (fun L : ℝ => ∑ l ∈ partitions (Finset.univ : Finset ι),
      ColdCumulant.coefficient l * (areaInv d L * ColdLoss.avgLoss bnd L z l)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (partitions (Finset.univ : Finset ι))
    (fun l _ => (loss_individual_limit o bnd regular C z l).const_mul (ColdCumulant.coefficient l))
  rw [surface_cancel o bnd C z closed n] at h
  exact h

theorem count_domination (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (flat : FlatBoundary (region U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → (d → ℤ)) (l : List (Finset ι)),
      l ∈ partitions (Finset.univ : Finset ι) → ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * ColdLoss.avgLoss bnd L z l| ≤ C*(∑ i, ‖vec (z i)‖) ∧
      |areaInv d L * WarmGainCount.avgGain bnd L z l| ≤ C*(∑ i, ‖vec (z i)‖) := by
  obtain ⟨A,a,h⟩ := linear_bound (Atoms.opened o) (Atoms.bounded bnd) flat
  let M := ∑ l ∈ partitions (Finset.univ : Finset ι), (l.length+1:ℝ)
  have m : 0 ≤ M := by unfold M; positivity
  refine ⟨A*M,mul_nonneg a m,?_⟩
  intro z l k L p
  have q := zero_lt_one.trans_le p
  have j := inv_pos.mpr q
  have g := h (ColdLoss.vectors z l) L⁻¹ j.le
  have e : A*L⁻¹*(∑ v ∈ ColdLoss.vectors z l, ‖v‖) = A*(∑ v ∈ ColdLoss.vectors z l, ‖v‖)*L⁻¹ := by ring
  have hL : areaInv d L * ColdLoss.avgLoss bnd L z l ≤ A*(∑ v ∈ ColdLoss.vectors z l, ‖v‖) := by
    rw [ColdLoss.normalized o bnd q z l,div_le_iff₀ j,← e]
    exact g.1
  have hG : areaInv d L * WarmGainCount.avgGain bnd L z l ≤ A*(∑ v ∈ ColdLoss.vectors z l, ‖v‖) := by
    rw [WarmGainCount.normalized o bnd q z l,div_le_iff₀ j,← e]
    exact g.2
  have lM : (l.length+1:ℝ) ≤ M :=
    Finset.single_le_sum (f := fun l : List (Finset ι) => (l.length+1:ℝ))
      (fun _ _ => by positivity) k
  have b : A*(∑ v ∈ ColdLoss.vectors z l, ‖v‖) ≤ A*M*(∑ i, ‖vec (z i)‖) := by
    refine (mul_le_mul_of_nonneg_left (ColdLoss.vector_norm_sum z l k) a).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lM (by positivity)) a
  rw [abs_of_nonneg (mul_nonneg (by unfold areaInv; positivity) (ColdLoss.average_nonneg bnd L z l)),
    abs_of_nonneg (mul_nonneg (by unfold areaInv; positivity) (WarmGainCount.average_nonneg bnd L z l))]
  exact ⟨hL.trans b,hG.trans b⟩

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.loss_individual_limit
#print axioms Lattice.CrossPoly.gain_individual_limit
#print axioms Lattice.CrossPoly.loss_cancellation
#print axioms Lattice.CrossPoly.count_domination
