module

public import Lattice.ColdLossWalk
public import Lattice.MultiLoss
public import Lattice.Atoms

/-!
# Exact averaging of simultaneous exits over the lattice cell
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Atoms Lattice.Rescale
namespace Lattice.ColdLoss

variable {d ι : Type*} [Fintype d]

def exitSet (U : Set (d → ℝ)) (V : Finset (d → ℤ)) :=
  {x | x ∈ U ∧ ∃ v ∈ V, x+latticeCast v ∉ U}

theorem exitSet_union (U : Set (d → ℝ)) (V : Finset (d → ℤ)) :
    exitSet U V = ⋃ v ∈ V, Continuum.Dilation.leave U (latticeCast v) := by
  ext x
  simp only [exitSet,mem_ofPred_eq,mem_iUnion,Continuum.Dilation.leave,Set.mem_sdiff,mem_preimage]
  constructor
  · rintro ⟨a,v,b,c⟩
    exact ⟨v,b,a,by rwa [add_comm]⟩
  rintro ⟨v,b,a,c⟩
  exact ⟨a,v,b,by rwa [add_comm]⟩

theorem exitSet_measurable (U : Set (d → ℝ)) (m : MeasurableSet U) (V : Finset (d → ℤ)) :
    MeasurableSet (exitSet U V) := by
  rw [exitSet_union]
  exact V.measurableSet_biUnion (fun _ _ => m.diff (m.preimage (measurable_const.add measurable_id)))

omit [Fintype d] in
theorem count_exact (U : Set (d → ℝ)) (θ : d → ℝ) (A : Finset (d → ℤ))
    (sample : ∀ i, i ∈ A ↔ latticeCast i+θ ∈ U)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    shiftCount (exitSet U (offsets z l)) θ = ((failed A z l).card:ENNReal) := by
  have hits (i : d → ℤ) :
      latticeCast i+θ ∈ exitSet U (offsets z l) ↔ i ∈ failed A z l := by
    change (_ ∧ ∃ v ∈ offsets z l, (latticeCast i+θ)+latticeCast v ∉ U) ↔ _
    rw [failed,Finset.mem_filter,← sample i]
    have k (v : d → ℤ) : i+v ∈ A ↔ (latticeCast i+θ)+latticeCast v ∈ U := by
      rw [sample,map_add,add_right_comm]
    simp_rw [k]
  unfold shiftCount
  rw [tsum_eq_sum (s:=failed A z l)]
  · rw [show (∑ i ∈ failed A z l,
        (exitSet U (offsets z l)).indicator (fun _ => (1:ENNReal)) (latticeCast i+θ)) =
      ∑ _i ∈ failed A z l, (1:ENNReal) from
        Finset.sum_congr rfl (fun i hi => indicator_of_mem ((hits i).mpr hi) _)]
    simp
  intro i hi
  exact indicator_of_notMem (fun h => hi ((hits i).mp h)) _

theorem average_exact (U : Set (d → ℝ)) (m : MeasurableSet U) (fin : volume U < ⊤)
    (A : (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ i, i ∈ A θ ↔ latticeCast i+θ ∈ U)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    IntegrableOn (fun θ => lossCount (A θ) z l) unitCell ∧
      (∫ θ in unitCell, lossCount (A θ) z l) = volume.real (exitSet U (offsets z l)) := by
  let B := exitSet U (offsets z l)
  let f := fun θ => lossCount (A θ) z l
  have bm : MeasurableSet B := exitSet_measurable U m _
  have bs : B ⊆ U := fun _ hx => hx.1
  have bf : volume B < ⊤ := (measure_mono bs).trans_lt fin
  have cell : MeasurableSet (unitCell : Set (d → ℝ)) := .pi Set.countable_univ fun _ _ => measurableSet_Ico
  have hm : Measurable (shiftCount B) := by
    apply Measurable.tsum
    intro i
    exact (measurable_const.indicator bm).comp (measurable_const.add measurable_id)
  have ae : f =ᵐ[volume.restrict unitCell] fun θ => (shiftCount B θ).toReal := by
    refine (ae_restrict_mem cell).mono fun θ hθ => ?_
    change f θ = (shiftCount (exitSet U (offsets z l)) θ).toReal
    rw [count_exact U θ (A θ) (sample θ hθ) z l,ENNReal.toReal_natCast]
    exact lossCount_eq _ _ _
  have fm : AEStronglyMeasurable f (volume.restrict unitCell) :=
    hm.ennreal_toReal.aestronglyMeasurable.congr ae.symm
  have nn : 0 ≤ᵐ[volume.restrict unitCell] f :=
    ae_of_all _ fun θ => lossCount_nonneg _ _ _
  have e : (∫⁻ θ in unitCell, ENNReal.ofReal (f θ)) = volume B := by
    rw [← shiftCount_integral B bm]
    apply setLIntegral_congr_fun cell
    intro θ hθ
    change ENNReal.ofReal (f θ) = shiftCount (exitSet U (offsets z l)) θ
    rw [show f θ = ((failed (A θ) z l).card:ℝ) from lossCount_eq _ _ _,
      count_exact U θ (A θ) (sample θ hθ) z l]
    simp
  refine ⟨⟨fm,(hasFiniteIntegral_iff_ofReal nn).mpr (e.trans_lt bf)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn fm,e]
  rfl

def vectors (z : ι → (d → ℤ)) (l : List (Finset ι)) : Finset (EuclideanSpace ℝ d) :=
  (offsets z l).image vec

theorem exitSet_region (U : Set (d → ℝ)) (V : Finset (d → ℤ)) :
    region (exitSet U V) = MultiLoss.exit (region U) (V.image vec) := by
  ext x
  change (x.ofLp ∈ U ∧ ∃ v ∈ V, x.ofLp+latticeCast v ∉ U) ↔
    x ∈ region U ∧ ∃ v ∈ V.image vec, x+v ∉ region U
  constructor
  · rintro ⟨a,v,b,c⟩
    exact ⟨a,vec v,Finset.mem_image_of_mem vec b,c⟩
  rintro ⟨a,v,b,c⟩
  obtain ⟨w,k,rfl⟩ := Finset.mem_image.mp b
  exact ⟨a,w,k,c⟩

theorem loss_real (U : Set (d → ℝ)) (m : MeasurableSet U) (V : Finset (d → ℤ)) :
    volume.real (exitSet U V) = MultiLoss.loss (region U) (V.image vec) := by
  have e := Atoms.size (exitSet_measurable U m V)
  rw [exitSet_region] at e
  exact congrArg ENNReal.toReal e.symm

variable {U : Set (d → ℝ)}

def avgLoss (bnd : Bornology.IsBounded U) (L : ℝ)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) : ℝ :=
  ∫ θ in unitCell, lossCount (sites bnd L θ) z l

theorem average (o : IsOpen U) (bnd : Bornology.IsBounded U) {L : ℝ} (p : 0 < L)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    IntegrableOn (fun θ => lossCount (sites bnd L θ) z l) unitCell ∧
      avgLoss bnd L z l = MultiLoss.loss (region (L • U)) (vectors z l) := by
  have m := (o.smul₀ p.ne').measurableSet
  have j := average_exact (L • U) m (bnd.smul₀ L).measure_lt_top
    (sites bnd L) (sampled bnd L) z l
  exact ⟨j.1,j.2.trans (loss_real (L • U) m _)⟩

omit [Fintype d] in
theorem region_scale (U : Set (d → ℝ)) {L : ℝ} (p : 0 < L) :
    region (L • U) = L • region U := by
  ext x
  change x.ofLp ∈ L • U ↔ x ∈ L • region U
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne',mem_smul_set_iff_inv_smul_mem₀ p.ne']
  rfl

theorem exit_scale (U : Set (EuclideanSpace ℝ d)) (V : Finset (EuclideanSpace ℝ d))
    {L : ℝ} (p : 0 < L) :
    MultiLoss.exit (L • U) V =
      L • MultiLoss.exit U (V.image (fun v => L⁻¹ • v)) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']
  change (x ∈ L • U ∧ ∃ v ∈ V, x+v ∉ L • U) ↔
    (L⁻¹ • x ∈ U ∧ ∃ w ∈ V.image (fun v => L⁻¹ • v), L⁻¹ • x+w ∉ U)
  simp only [mem_smul_set_iff_inv_smul_mem₀ p.ne',smul_add]
  constructor
  · rintro ⟨a,v,b,c⟩
    exact ⟨a,L⁻¹ • v,Finset.mem_image_of_mem _ b,c⟩
  rintro ⟨a,w,b,c⟩
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp b
  exact ⟨a,v,hv,c⟩

theorem normalized (o : IsOpen U) (bnd : Bornology.IsBounded U) {L : ℝ} (p : 0 < L)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) :
    areaInv d L * avgLoss bnd L z l =
      MultiLoss.loss (region U) ((vectors z l).image (fun v => L⁻¹ • v))/L⁻¹ := by
  rw [(average o bnd p z l).2,region_scale U p]
  unfold MultiLoss.loss
  rw [exit_scale _ _ p,Measure.real,Measure.addHaar_smul_of_nonneg volume p.le,
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun d ℝ).toBasis,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),areaInv,div_inv_eq_mul]
  field_simp
  rfl

end Lattice.ColdLoss
