module

public import Lattice.LevelDefs

/-! Normalized Lebesgue measures in the level-coordinate parametrization. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter UnitAddTorus
open scoped Classical ENNReal
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelVolume

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ}

abbrev baseSet (f : E d → ℝ) (ε : ℝ) : Set (E d) :=
  {x | x ∈ unitCell ∧ |f x| < ε}

def baseMeasure (f : E d → ℝ) (ε : ℝ) : Measure (carrier f ε) :=
  (volume : Measure (E d)).comap Subtype.val

def density (H : E d × ℝ → E d × ℝ) (v : carrier f ε → ℝ)
    (x : carrier f ε) : ℝ :=
  jacobian H (x.val,0)*v x/(4*ε)

def sigma (H : E d × ℝ → E d × ℝ) (v : carrier f ε → ℝ) : Measure (carrier f ε) :=
  (baseMeasure f ε).withDensity (fun x => ENNReal.ofReal (density H v x))

theorem measurable_cell : MeasurableSet (unitCell : Set (E d)) :=
  .pi Set.countable_univ fun _ _ => measurableSet_Ico

theorem base_measurable (hf : Measurable f) : MeasurableSet (baseSet f ε) :=
  measurable_cell.inter (measurableSet_lt (by simpa only [Real.norm_eq_abs] using hf.norm)
    measurable_const)

theorem base_finite (hf : Measurable f) :
    IsFiniteMeasure (baseMeasure f ε) := by
  constructor
  unfold baseMeasure
  have hc : ((volume : Measure (E d)).comap (Subtype.val : carrier f ε → E d)) Set.univ =
      volume (baseSet f ε) := by
    have he : MeasurableEmbedding (Subtype.val : carrier f ε → E d) :=
      MeasurableEmbedding.subtype_coe (base_measurable hf)
    calc
      _ = volume (Subtype.val '' (Set.univ : Set (carrier f ε))) :=
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs => he.measurableSet_image.mpr hs) _ MeasurableSet.univ
      _ = _ := by
        congr 1
        ext x
        constructor
        · rintro ⟨y,_,rfl⟩
          exact y.property
        · intro hx
          exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  rw [hc]
  have h : volume (baseSet f ε) ≤ 1 := by
    rw [← unitCell_volume (ι := d)]
    exact measure_mono (fun _ hx => hx.1)
  exact h.trans_lt (by simp)

theorem sigma_finite (hf : Measurable f) (p : 0 < ε)
    (H : E d × ℝ → E d × ℝ) (v : carrier f ε → ℝ)
    {M N : ℝ} (hM : 0 ≤ M) (_hN : 0 ≤ N)
    (hj : ∀ x : carrier f ε, jacobian H (x.val,0) ≤ M)
    (hv : ∀ x, 0 < v x ∧ v x ≤ N) :
    IsFiniteMeasure (sigma H v) := by
  have := base_finite (ε := ε) hf
  unfold sigma
  apply isFiniteMeasure_withDensity
  have hb : ∀ x, ENNReal.ofReal (density H v x) ≤ ENNReal.ofReal (M*N/(4*ε)) := by
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (hj x) (hv x).2 (hv x).1.le hM
  apply ne_of_lt
  refine (lintegral_mono hb).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem outside_finite (g : UnitAddTorus d → ℝ) (ε : ℝ) :
    IsFiniteMeasure (LevelDefs.outside g ε) := by
  constructor
  unfold LevelDefs.outside
  rw [smul_apply]
  apply ENNReal.mul_lt_top
  · exact ENNReal.inv_lt_top.mpr (by norm_num)
  · exact measure_lt_top _ _

omit [Fintype d] in
theorem measurable_wrap : Measurable (Angular.wrap : E d → UnitAddTorus d) := by
  apply Measurable.of_eval
  intro i
  exact AddCircle.measurable_mk'.comp (measurable_pi_apply i)

omit [Fintype d] in
theorem wrap_periodic (x : E d) (n : d → ℤ) :
    Angular.wrap (x+latticeCast n) = Angular.wrap x := by
  ext i
  change ((x i + (n i:ℝ):ℝ):UnitAddCircle) = (x i:UnitAddCircle)
  rw [AddCircle.coe_add]
  simp

theorem integral_cell (F : UnitAddTorus d → ℝ) :
    (∫ z, F z) = ∫ x in unitCell, F (Angular.wrap x) := by
  have h := UnitAddTorus.integral_preimage F (0:d→ℝ)
  have e : {x : E d | ∀ i, x i ∈ Ioc ((0:d→ℝ) i) ((0:d→ℝ) i+1)} =
      Set.pi Set.univ (fun _ : d => Ioc (0:ℝ) 1) := by ext x; simp
  rw [e] at h
  change (∫ z, F z ∂Measure.pi (fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _ at h
  have ev : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  change (∫ z, F z ∂Measure.pi (fun _ : d => (volume : Measure UnitAddCircle))) = _
  simp_rw [ev]
  have eq : (Set.pi Set.univ (fun _ : d => Ioc (0:ℝ) 1)) =ᵐ[(volume : Measure (E d))]
      (unitCell : Set (E d)) :=
    (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : d => (volume : Measure ℝ))
      (f := fun _ => 0) (g := fun _ => 1)).trans
      (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : d => (volume : Measure ℝ))
        (f := fun _ => 0) (g := fun _ => 1)).symm
  exact h.trans (setIntegral_congr_set eq)

theorem integral_base (g F : UnitAddTorus d → ℝ) (hg : Measurable g) :
    (∫ x in baseSet (g ∘ Angular.wrap) ε, F (Angular.wrap x)) =
      ∫ z in {z | |g z| < ε}, F z := by
  let B : Set (UnitAddTorus d) := {z | |g z| < ε}
  have hB : MeasurableSet B := measurableSet_lt (by simpa only [Real.norm_eq_abs] using hg.norm)
    measurable_const
  rw [← integral_indicator hB,integral_cell]
  have e : (fun x : E d => B.indicator F (Angular.wrap x)) =
      (Angular.wrap ⁻¹' B).indicator (F ∘ Angular.wrap) := by
    funext x
    by_cases h : Angular.wrap x ∈ B <;> simp [h]
  rw [e,setIntegral_indicator (hB.preimage measurable_wrap)]
  rfl

#print axioms sigma_finite
#print axioms integral_base

end Lattice.LevelVolume
