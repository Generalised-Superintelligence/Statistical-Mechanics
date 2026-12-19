module

public import Lattice.WarmGainCountAverage
public import Lattice.WarmGain
public import Lattice.ColdLossGeometry

/-!
# Exterior first variation for averaged lattice displacement counts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators Pointwise InnerProductSpace
open Continuum.BlockRotation
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Lattice.Rescale Lattice.Atoms Lattice.ConvexSample
namespace Lattice.WarmGainCount

private theorem image_decEq {X Y : Type*} (q r : DecidableEq Y) (f : X → Y) (S : Finset X) :
    @Finset.image X Y q f S = @Finset.image X Y r f S :=
  congrArg (fun w => @Finset.image X Y w f S) (Subsingleton.elim q r)

variable {d ι : Type*} [Fintype d] {U : Set (d → ℝ)}

theorem gainCount_le {G : Type*} [AddCommGroup G] (A : Finset G)
    (z : ι → G) (l : List (Finset ι)) : gainCount A z l ≤ (l.length+1:ℝ)*A.card := by
  have h : (gained A z l).card ≤ (l.length+1)*A.card := by
    unfold gained
    refine (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _v ∈ ColdLoss.offsets z l, A.card :=
        Finset.sum_le_sum fun v _ => Finset.card_image_le
      _ = (ColdLoss.offsets z l).card*A.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (ColdLoss.offsets_card z l)
  unfold gainCount
  exact_mod_cast h

theorem average (o : IsOpen U) (bnd : Bornology.IsBounded U) {L : ℝ} (p : 0 < L)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    IntegrableOn (fun θ => gainCount (sites bnd L θ) z l) Lattice.Crystal.unitCell ∧
      avgGain bnd L z l = WarmGain.gain (region (L • U)) (ColdLoss.vectors z l) :=
  average_geom o bnd p z l

theorem normalized (o : IsOpen U) (bnd : Bornology.IsBounded U) {L : ℝ} (p : 0 < L)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    areaInv d L * avgGain bnd L z l =
      WarmGain.gain (region U) ((ColdLoss.vectors z l).image (fun v => L⁻¹ • v))/L⁻¹ :=
  normalized_geom o bnd p z l

theorem individual_limit (o : IsOpen U) (bnd : Bornology.IsBounded U)
    {S : Finset (Patch (region U))} (a : Partition S)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    Tendsto (fun L : ℝ => areaInv d L * avgGain bnd L z l) atTop
      (𝓝 (∫ u, MultiLoss.peak ((ColdLoss.vectors z l).image Neg.neg) u ∂area a)) := by
  have t : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0:ℝ)).mono (fun L p => inv_pos.mpr p)⟩
  have h := WarmGain.first_variation (Atoms.opened o) (Atoms.bounded bnd) a (ColdLoss.vectors z l)
  rw [image_decEq (Classical.decEq (EuclideanSpace ℝ d))
    (inferInstance : DecidableEq (EuclideanSpace ℝ d)) Neg.neg (ColdLoss.vectors z l)] at h
  refine (h.comp t).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
  simp only [Function.comp_apply]
  rw [image_decEq (Classical.decEq (EuclideanSpace ℝ d))
    (inferInstance : DecidableEq (EuclideanSpace ℝ d)) (fun v => L⁻¹ • v) (ColdLoss.vectors z l)]
  exact (normalized o bnd p z l).symm

variable [Fintype ι] [DecidableEq ι]

/-- Exterior counts have the same surface-order displacement majorant as
the interior loss counts. -/
theorem domination (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (smooth : Smooth (region U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → (d → ℤ)) (l : List (Finset ι)),
      l ∈ partitions (Finset.univ : Finset ι) → ∀ L : ℝ, 1 ≤ L →
      areaInv d L * avgGain bnd L z l ≤ C*(∑ i, ‖vec (z i)‖) := by
  obtain ⟨A,a,h⟩ := WarmGain.linear_bound (Atoms.opened o) (Atoms.bounded bnd) smooth
  let M := ∑ l ∈ partitions (Finset.univ : Finset ι), (l.length+1:ℝ)
  have m : 0 ≤ M := by unfold M; positivity
  refine ⟨A*M,mul_nonneg a m,?_⟩
  intro z l k L p
  have q := zero_lt_one.trans_le p
  have j := inv_pos.mpr q
  rw [normalized o bnd q z l]
  have v : WarmGain.gain (region U) ((ColdLoss.vectors z l).image (fun v => L⁻¹ • v))/L⁻¹ ≤
      A*(∑ v ∈ ColdLoss.vectors z l, ‖v‖) := by
    rw [div_le_iff₀ j]
    have e := h (ColdLoss.vectors z l) L⁻¹ j.le
    rw [image_decEq (Classical.decEq (EuclideanSpace ℝ d))
      (inferInstance : DecidableEq (EuclideanSpace ℝ d)) (fun v => L⁻¹ • v) (ColdLoss.vectors z l)] at e
    exact e.trans_eq (by ring)
  have lM : (l.length+1:ℝ) ≤ M :=
    Finset.single_le_sum (f := fun l : List (Finset ι) => (l.length+1:ℝ))
      (fun _ _ => by positivity) k
  refine v.trans ((mul_le_mul_of_nonneg_left (ColdLoss.vector_norm_sum z l k) a).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lM (by positivity)) a

theorem domination_abs (o : IsOpen U) (bnd : Bornology.IsBounded U)
    (smooth : Smooth (region U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → (d → ℤ)) (l : List (Finset ι)),
      l ∈ partitions (Finset.univ : Finset ι) → ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * avgGain bnd L z l| ≤ C*(∑ i, ‖vec (z i)‖) := by
  obtain ⟨C,c,h⟩ := domination (ι:=ι) o bnd smooth
  refine ⟨C,c,?_⟩
  intro z l k L p
  rw [abs_of_nonneg (mul_nonneg (by unfold areaInv; positivity) (average_nonneg bnd L z l))]
  exact h z l k L p

end Lattice.WarmGainCount
#print axioms Lattice.WarmGainCount.individual_limit
#print axioms Lattice.WarmGainCount.domination_abs
