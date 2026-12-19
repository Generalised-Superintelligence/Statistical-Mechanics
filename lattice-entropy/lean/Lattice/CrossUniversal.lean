module

public import Lattice.CrossUniversalBalance

/-!
# Uniform lattice variance law through the thermal crossover
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped Classical Lattice.Symbol RealInnerProductSpace
open Continuum.Directions Continuum.SinhWindow Continuum.ThermalKernel
open Continuum.Dilation Continuum.Cosine Continuum.SpectralBody Continuum.FirstVariation
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GeometricExpansion Continuum.ThresholdBand
open Lattice.Atoms Lattice.Surface Lattice.Symbol Lattice.ColdVariance
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
namespace Lattice.CrossUniversal

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

theorem mean_abs_triangle (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (hl : 0 < L) {a : UnitAddTorus d → ℝ} (ha : Occupation a) (P Q : ℝ) :
    (∫ θ in unitCell, |areaInv d L * excess a (sites bnd L θ)-P|) ≤
      (∫ θ in unitCell, |areaInv d L * excess a (sites bnd L θ)-Q|) + |Q-P| := by
  let μ := (volume : Measure (d → ℝ)).restrict unitCell
  have muOne : μ Set.univ = 1 := by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,CrossVariance.unitCell_volume]
  let _ : IsFiniteMeasure μ := ⟨by rw [muOne]; exact ENNReal.one_lt_top⟩
  let f := fun θ => areaInv d L * excess a (sites bnd L θ)
  obtain ⟨fi,_⟩ := CrossVariance.real_shift_mean op bnd hl ha
  have f_int : Integrable f μ := fi.const_mul _
  have ip : Integrable (fun θ => f θ-P) μ := f_int.sub (integrable_const _)
  have iq : Integrable (fun θ => f θ-Q) μ := f_int.sub (integrable_const _)
  change (∫ θ, |f θ-P| ∂μ) ≤ _
  calc
    _ ≤ ∫ θ, |f θ-Q|+|Q-P| ∂μ :=
      integral_mono ip.abs (iq.abs.add (integrable_const _)) (fun _ => abs_sub_le _ _ _)
    _ = _ := by
      rw [integral_add iq.abs (integrable_const _),integral_const,smul_eq_mul,
        show μ.real univ = 1 by simp [Measure.real,muOne],one_mul]

variable [Nonempty d] {P : Finset (Patch (region D))}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Surface X (EuclideanSpace ℝ d)) {g : UnitAddTorus d → ℝ} {K r : ℝ}

/-- The explicit cold prediction controls the averaged variance and
the mean absolute error uniformly in the thermal crossover. All individual
shifts have a bounded remainder, including exceptional shifts. -/
theorem crossover (A : Partition P)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty) (smooth : Smooth (region D))
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) (T0 : ℝ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : ℝ, 0 < T → T ≤ T0 →
      |WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T L -
        prediction σ s A g L T| ≤ C*T^(1/4:ℝ) ∧
      |areaInv d L * Surface.average (FermiDirac.fermi g T) (sites bnd L) -
        prediction σ s A g L T| ≤ C*(1/L^(1/3:ℝ)+T^(1/4:ℝ)) ∧
      (∫ θ in unitCell, |areaInv d L * excess (FermiDirac.fermi g T) (sites bnd L θ) -
        prediction σ s A g L T|) ≤ C*(1/L^(1/4:ℝ)+T^(1/4:ℝ)) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (FermiDirac.fermi g T) (sites bnd L θ) -
        prediction σ s A g L T| ≤ H := by
  obtain ⟨Ce,ce,E⟩ := expression_bound σ s A op bnd ne smooth chart hk T0
  obtain ⟨Cv,Bv,Hv,cv,bv,hv,V⟩ := CrossVariance.crossover σ s A op bnd ne smooth chart hk
  let C := Ce+Cv+Bv
  let H := Hv+Ce*(max T0 0)^(1/4:ℝ)
  have c : 0 ≤ C := by unfold C; positivity
  have eh : Ce ≤ C := by unfold C; linarith
  have vh : Cv ≤ C := by unfold C; linarith
  have bh : Bv ≤ C := by unfold C; linarith
  refine ⟨C,H,c,by unfold H; positivity,fun L hl T ht ht0 => ?_⟩
  let F := FermiDirac.fermi g T
  let P := prediction σ s A g L T
  let Q := WarmVariance.expression σ s D (halfArea A) F T L
  have he : |Q-P| ≤ Ce*T^(1/4:ℝ) := E L hl T ht ht0
  obtain ⟨hmean,habs,hpoint⟩ := V L hl T ht
  have ep : |Q-P| ≤ C*T^(1/4:ℝ) :=
    he.trans (mul_le_mul_of_nonneg_right eh (by positivity))
  have alp (p : ℝ) : 0 ≤ L^p := Real.rpow_nonneg (zero_le_one.trans hl) _
  refine ⟨ep,?_,?_,?_⟩
  · exact (abs_sub_le _ Q _).trans ((add_le_add hmean he).trans (by
      rw [mul_add,← div_eq_mul_one_div]
      exact add_le_add (div_le_div_of_nonneg_right vh (alp _))
        (mul_le_mul_of_nonneg_right eh (by positivity))))
  · have i := mean_abs_triangle op bnd (zero_lt_one.trans_le hl)
        (FermiDirac.admissible chart ht) P Q
    refine i.trans ((add_le_add habs he).trans ?_)
    rw [mul_add,← div_eq_mul_one_div]
    exact add_le_add (div_le_div_of_nonneg_right bh (alp _))
      (mul_le_mul_of_nonneg_right eh (by positivity))
  · intro θ hθ
    have hT : T^(1/4:ℝ) ≤ (max T0 0)^(1/4:ℝ) :=
      Real.rpow_le_rpow ht.le (ht0.trans (le_max_left _ _)) (by positivity)
    exact (abs_sub_le _ Q _).trans (add_le_add (hpoint θ hθ)
      (he.trans (mul_le_mul_of_nonneg_left hT ce)))

end Lattice.CrossUniversal
