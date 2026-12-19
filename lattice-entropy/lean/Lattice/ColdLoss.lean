module

public import Lattice.ColdLossGeometry
public import Continuum.GraphVariance

/-!
# Cancellation of the area-order mean for closed cumulant walks
-/

@[expose] public section
noncomputable section
open Set Topology Filter MeasureTheory
open scoped Classical BigOperators Pointwise InnerProductSpace
open Continuum.BlockRotation
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Continuum.Directions (Sphere)
open Lattice.Rescale Lattice.Atoms
namespace Lattice.ColdLoss

private theorem image_decEq {X Y : Type*} (q r : DecidableEq Y) (f : X → Y) (S : Finset X) :
    @Finset.image X Y q f S = @Finset.image X Y r f S :=
  congrArg (fun w => @Finset.image X Y w f S) (Subsingleton.elim q r)

variable {d ι : Type*} [Fintype d] {U : Set (d → ℝ)}

theorem average_nonneg (bnd : Bornology.IsBounded U) (L : ℝ)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) : 0 ≤ avgLoss bnd L z l :=
  integral_nonneg (fun _ => lossCount_nonneg _ _ _)

theorem individual_limit (o : IsOpen U) (bnd : Bornology.IsBounded U)
    {S : Finset (Patch (region U))} (a : Partition S)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    Tendsto (fun L : ℝ => areaInv d L * avgLoss bnd L z l) atTop
      (𝓝 (∫ u, MultiLoss.peak (vectors z l) u ∂area a)) := by
  have t : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0:ℝ)).mono (fun L p => inv_pos.mpr p)⟩
  have h := MultiLoss.first_variation (Atoms.opened o) (Atoms.bounded bnd) a (vectors z l)
  refine (h.comp t).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  simp only [Function.comp_apply]
  rw [image_decEq (Classical.decEq (EuclideanSpace ℝ d))
    (inferInstance : DecidableEq (EuclideanSpace ℝ d)) (fun v => L⁻¹ • v) (vectors z l)]
  exact (normalized o bnd p z l).symm

variable [Fintype ι] [DecidableEq ι]

theorem surface_cancel {S : Finset (Patch (region U))} (a : Partition S)
    (z : ι → (d → ℤ)) (closed : ∑ i, z i = 0) (n : 3 ≤ Fintype.card ι) :
    ∑ l ∈ partitions (Finset.univ : Finset ι),
      ColdCumulant.coefficient l * (∫ u, MultiLoss.peak (vectors z l) u ∂area a) = 0 := by
  have I (l : List (Finset ι)) : Integrable (MultiLoss.peak (vectors z l)) (area a) :=
    (MultiLoss.peak_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (partitions (Finset.univ : Finset ι))
    (fun l _ => (I l).const_mul (ColdCumulant.coefficient l))]
  have e (u : Sphere (EuclideanSpace ℝ d)) :
      (∑ l ∈ partitions (Finset.univ : Finset ι),
        ColdCumulant.coefficient l * MultiLoss.peak (vectors z l) u) = 0 := by
    simp_rw [peak_eq]
    apply ColdCumulant.cancel
    · rw [← map_sum,closed,map_zero]
    simpa using n
  simp_rw [e,integral_zero]

theorem cancellation_partition (o : IsOpen U) (bnd : Bornology.IsBounded U)
    {S : Finset (Patch (region U))} (a : Partition S)
    (z : ι → (d → ℤ)) (closed : ∑ i, z i = 0) (n : 3 ≤ Fintype.card ι) :
    Tendsto (fun L : ℝ => ∑ l ∈ partitions (Finset.univ : Finset ι),
      ColdCumulant.coefficient l * (areaInv d L * avgLoss bnd L z l)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (partitions (Finset.univ : Finset ι))
    (fun l _ => (individual_limit o bnd a z l).const_mul (ColdCumulant.coefficient l))
  rw [surface_cancel a z closed n] at h
  exact h

/-- Every closed walk of order at least three has zero area-order
coefficient after taking the ordered cumulant sum and the shift mean. -/
theorem cancellation (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (smooth : Smooth (region U)) (z : ι → (d → ℤ))
    (closed : ∑ i, z i = 0) (n : 3 ≤ Fintype.card ι) :
    Tendsto (fun L : ℝ => ∑ l ∈ partitions (Finset.univ : Finset ι),
      ColdCumulant.coefficient l * (areaInv d L * avgLoss bnd L z l)) atTop (𝓝 0) := by
  let D : Continuum.Band.Window (EuclideanSpace ℝ d) :=
    ⟨region U,(Atoms.opened o).measurableSet,Atoms.bounded bnd⟩
  obtain ⟨S,⟨a⟩⟩ := Continuum.GraphVariance.chart (D:=D) smooth
  exact cancellation_partition o bnd a z closed n

/-- The normalized shift mean of every individual walk is dominated
uniformly in the scale by the total length of the original displacements. -/
theorem domination (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (smooth : Smooth (region U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → (d → ℤ)) (l : List (Finset ι)),
      l ∈ partitions (Finset.univ : Finset ι) → ∀ L : ℝ, 1 ≤ L →
      areaInv d L * avgLoss bnd L z l ≤ C*(∑ i, ‖vec (z i)‖) := by
  obtain ⟨A,a,h⟩ := MultiLoss.linear_bound (Atoms.opened o) (Atoms.bounded bnd) smooth
  let M := ∑ l ∈ partitions (Finset.univ : Finset ι), (l.length+1:ℝ)
  have m : 0 ≤ M := by unfold M; positivity
  refine ⟨A*M,mul_nonneg a m,?_⟩
  intro z l k L p
  have q := zero_lt_one.trans_le p
  have j := inv_pos.mpr q
  rw [normalized o bnd q z l]
  have v : MultiLoss.loss (region U) ((vectors z l).image (fun v => L⁻¹ • v))/L⁻¹ ≤
      A*(∑ v ∈ vectors z l, ‖v‖) := by
    rw [div_le_iff₀ j]
    have e := h (vectors z l) L⁻¹ j.le
    rw [image_decEq (Classical.decEq (EuclideanSpace ℝ d))
      (inferInstance : DecidableEq (EuclideanSpace ℝ d)) (fun v => L⁻¹ • v) (vectors z l)] at e
    exact e.trans_eq (by ring)
  have lM : (l.length+1:ℝ) ≤ M :=
    Finset.single_le_sum (f := fun l : List (Finset ι) => (l.length+1:ℝ))
      (fun _ _ => by positivity) k
  refine v.trans ((mul_le_mul_of_nonneg_left (vector_norm_sum z l k) a).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lM (by positivity)) a

theorem domination_abs (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (smooth : Smooth (region U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → (d → ℤ)) (l : List (Finset ι)),
      l ∈ partitions (Finset.univ : Finset ι) → ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * avgLoss bnd L z l| ≤ C*(∑ i, ‖vec (z i)‖) := by
  obtain ⟨C,c,h⟩ := domination (ι:=ι) o bnd smooth
  refine ⟨C,c,?_⟩
  intro z l k L p
  rw [abs_of_nonneg (mul_nonneg (by unfold areaInv; positivity) (average_nonneg bnd L z l))]
  exact h z l k L p

end Lattice.ColdLoss
