module

public import Lattice.WarmGainCountBase
public import Lattice.ColdLossCount

/-!
# Exact shift averaging and scaling of exterior counts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ENNReal
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
namespace Lattice.WarmGainCount

variable {d ι : Type*} [Fintype d]

theorem gainSet_finite (U : Set (d → ℝ)) (m : MeasurableSet U) (hf : volume U < ⊤)
    (V : Finset (d → ℤ)) : volume (ColdLoss.exitSet Uᶜ V) < ⊤ := by
  have sub : ColdLoss.exitSet Uᶜ V ⊆ ⋃ v ∈ V, (fun x => x+latticeCast v) ⁻¹' U := by
    intro x hx
    obtain ⟨_,v,hv,hi⟩ := hx
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,by simpa only [mem_compl_iff,not_not,mem_preimage] using hi⟩⟩
  refine ((measure_mono sub).trans (measure_biUnion_finset_le V _)).trans_lt ?_
  apply ENNReal.sum_lt_top.mpr
  intro v hv
  rwa [(measurePreserving_add_right volume (latticeCast v)).measure_preimage m.nullMeasurableSet]

omit [Fintype d] in
theorem count_exact (U : Set (d → ℝ)) (θ : d → ℝ) (A : Finset (d → ℤ))
    (sample : ∀ i, i ∈ A ↔ latticeCast i+θ ∈ U)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    shiftCount (ColdLoss.exitSet Uᶜ (ColdLoss.offsets z l)) θ =
      ((gained A z l).card:ENNReal) := by
  have hits (i : d → ℤ) :
      latticeCast i+θ ∈ ColdLoss.exitSet Uᶜ (ColdLoss.offsets z l) ↔ i ∈ gained A z l := by
    change (latticeCast i+θ ∈ Uᶜ ∧ ∃ v ∈ ColdLoss.offsets z l,
      (latticeCast i+θ)+latticeCast v ∉ Uᶜ) ↔ _
    rw [mem_gained,mem_compl_iff,← sample i]
    have k (v : d → ℤ) : i+v ∈ A ↔ (latticeCast i+θ)+latticeCast v ∉ Uᶜ := by
      rw [sample,map_add,add_right_comm,mem_compl_iff,not_not]
    simp_rw [k]
  unfold shiftCount
  rw [tsum_eq_sum (s:=gained A z l)]
  · rw [show (∑ i ∈ gained A z l,
        (ColdLoss.exitSet Uᶜ (ColdLoss.offsets z l)).indicator (fun _ => (1:ENNReal))
          (latticeCast i+θ)) = ∑ _i ∈ gained A z l, (1:ENNReal) from
        Finset.sum_congr rfl (fun i hi => indicator_of_mem ((hits i).mpr hi) _)]
    simp
  intro i hi
  exact indicator_of_notMem (fun h => hi ((hits i).mp h)) _

theorem average_exact (U : Set (d → ℝ)) (m : MeasurableSet U) (fin : volume U < ⊤)
    (A : (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ i, i ∈ A θ ↔ latticeCast i+θ ∈ U)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    IntegrableOn (fun θ => gainCount (A θ) z l) unitCell ∧
      (∫ θ in unitCell, gainCount (A θ) z l) =
        volume.real (ColdLoss.exitSet Uᶜ (ColdLoss.offsets z l)) := by
  let B := ColdLoss.exitSet Uᶜ (ColdLoss.offsets z l)
  let f := fun θ => gainCount (A θ) z l
  have bm : MeasurableSet B := ColdLoss.exitSet_measurable Uᶜ m.compl _
  have bf : volume B < ⊤ := gainSet_finite U m fin _
  have cell : MeasurableSet (unitCell : Set (d → ℝ)) := .pi Set.countable_univ fun _ _ => measurableSet_Ico
  have hm : Measurable (shiftCount B) := by
    apply Measurable.tsum
    intro i
    exact (measurable_const.indicator bm).comp (measurable_const.add measurable_id)
  have ae : f =ᵐ[volume.restrict unitCell] fun θ => (shiftCount B θ).toReal := by
    refine (ae_restrict_mem cell).mono fun θ hθ => ?_
    change f θ = (shiftCount (ColdLoss.exitSet Uᶜ (ColdLoss.offsets z l)) θ).toReal
    rw [count_exact U θ (A θ) (sample θ hθ) z l,ENNReal.toReal_natCast]
    rfl
  have fm : AEStronglyMeasurable f (volume.restrict unitCell) :=
    hm.ennreal_toReal.aestronglyMeasurable.congr ae.symm
  have nn : 0 ≤ᵐ[volume.restrict unitCell] f := ae_of_all _ fun θ => gainCount_nonneg _ _ _
  have e : (∫⁻ θ in unitCell, ENNReal.ofReal (f θ)) = volume B := by
    rw [← shiftCount_integral B bm]
    apply setLIntegral_congr_fun cell
    intro θ hθ
    change ENNReal.ofReal (f θ) = shiftCount (ColdLoss.exitSet Uᶜ (ColdLoss.offsets z l)) θ
    rw [count_exact U θ (A θ) (sample θ hθ) z l]
    simp [f,gainCount]
  refine ⟨⟨fm,(hasFiniteIntegral_iff_ofReal nn).mpr (e.trans_lt bf)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn fm,e]
  rfl

variable {U : Set (d → ℝ)}

theorem average_geom (o : IsOpen U) (bnd : Bornology.IsBounded U) {L : ℝ} (p : 0 < L)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    IntegrableOn (fun θ => gainCount (sites bnd L θ) z l) unitCell ∧
      avgGain bnd L z l =
        volume.real (MultiLoss.exit (region (L • U))ᶜ (ColdLoss.vectors z l)) := by
  have m := (o.smul₀ p.ne').measurableSet
  have j := average_exact (L • U) m (bnd.smul₀ L).measure_lt_top
    (sites bnd L) (sampled bnd L) z l
  refine ⟨j.1,j.2.trans ?_⟩
  exact ColdLoss.loss_real ((L • U)ᶜ) m.compl (ColdLoss.offsets z l)

theorem average_nonneg (bnd : Bornology.IsBounded U) (L : ℝ)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) : 0 ≤ avgGain bnd L z l :=
  integral_nonneg (fun _ => gainCount_nonneg _ _ _)

omit [Fintype d] in
theorem complement_scale (D : Set (EuclideanSpace ℝ d)) {L : ℝ} (p : 0 < L) :
    (L • D)ᶜ = L • Dᶜ := by
  ext x
  rw [mem_compl_iff,mem_smul_set_iff_inv_smul_mem₀ p.ne',
    mem_smul_set_iff_inv_smul_mem₀ p.ne',mem_compl_iff]

theorem normalized_geom (o : IsOpen U) (bnd : Bornology.IsBounded U) {L : ℝ} (p : 0 < L)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    areaInv d L * avgGain bnd L z l =
      volume.real (MultiLoss.exit (region U)ᶜ
        ((ColdLoss.vectors z l).image (fun v => L⁻¹ • v)))/L⁻¹ := by
  rw [(average_geom o bnd p z l).2,ColdLoss.region_scale U p,complement_scale (region U) p,
    ColdLoss.exit_scale _ _ p,Measure.real,Measure.addHaar_smul_of_nonneg volume p.le,
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun d ℝ).toBasis,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),areaInv,div_inv_eq_mul]
  field_simp
  rfl

end Lattice.WarmGainCount
#print axioms Lattice.WarmGainCount.average_geom
#print axioms Lattice.WarmGainCount.normalized_geom
