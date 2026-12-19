module

public import Lattice.LevelColdNormal

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped Classical RealInnerProductSpace Lattice.Symbol Lattice.Angular
open Continuum.Directions Continuum.ThresholdBand Continuum.ThresholdSpectrum
open Continuum.LogisticLaw Continuum.ScaleSpectrum Continuum.GeometricExpansion
open Continuum.Cosine
namespace Lattice.LevelCold

variable {d : Type*} [Fintype d]
  {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)}
  {g : UnitAddTorus d → ℝ} {K r : ℝ}
variable (a : Chart volume σ S g (ThresholdVariance.shift g) K r)

def seaSet (g : UnitAddTorus d → ℝ) := {z | g z < 0}

include a in
omit [IsFiniteMeasure σ] in
theorem seaSet_measurable : MeasurableSet (seaSet g) :=
  measurableSet_lt a.regular measurable_const

include a in
omit [IsFiniteMeasure σ] in
theorem increment_periodic (y : EuclideanSpace ℝ d) :
    LocalIncrement.increment (LevelCooling.cold g) y =
      VarianceArea.periodic (seaSet g) y := by
  rw [← LocalIncrement.identity (LevelCooling.cold_admissible a),
    show LevelCooling.cold g = Symbol.filled (seaSet g) from rfl,
    Wrapped.loss_eq (seaSet_measurable a)]
  rfl

omit [IsFiniteMeasure σ] in
theorem cost_nonneg (hK : 2 ≤ K) : 0 ≤ Continuum.ThresholdBand.cost a := by
  unfold Continuum.ThresholdBand.cost Continuum.ThresholdChart.price
  positivity

/-- The frozen-direction model remains valid at temperature zero.
The estimate is inherited from the thermal chart with no new hypothesis
concerning the cold sea. -/
theorem local_residue (hK : 2 ≤ K) {y : EuclideanSpace ℝ d} (hy : ‖y‖ ≤ r) :
    |VarianceArea.periodic (seaSet g) y - width (normals σ S) y| ≤
      Continuum.ThresholdBand.cost a * ‖y‖^2 := by
  rw [← increment_periodic a]
  have hlim := ((cooling_increment a hK y).sub (cooling_normal σ S y)).abs
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with T hT
  have h := Continuum.ThresholdBand.local_bound a (Continuum.LogisticLaw.regular hK) hT hy
  have e : Continuum.ThresholdBand.test law T g (ThresholdVariance.shift g y) =
      fun z => (FermiDirac.fermi g T z - FermiDirac.fermi g T (z+Angular.rotate y))^2 := by
    funext z
    unfold Continuum.ThresholdBand.test
    rw [Continuum.LogisticLaw.value hT,Continuum.LogisticLaw.value hT]
    rfl
  rw [e] at h
  exact h

theorem width_bound (y : EuclideanSpace ℝ d) : width (normals σ S) y ≤ σ.real univ * ‖y‖ := by
  rw [width_normals]
  have hi : Integrable (fun x => |⟪S.normal x,y⟫|) σ := by
    apply (integrable_const ‖y‖).mono'
    · exact ((continuous_id.inner continuous_const).abs.measurable.comp S.meas).aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_abs]
        exact normal_projection S x y
  simpa only [integral_const,smul_eq_mul] using
    integral_mono hi (integrable_const ‖y‖) (normal_projection S · y)

include a in
theorem profile (hK : 2 ≤ K) : ∃ B, Profile (Momentum.atoms (seaSet g)) B := by
  let M := Continuum.ThresholdBand.cost a
  let B := max (σ.real univ+M*r) (2*M)
  have hM : 0 ≤ M := cost_nonneg a hK
  have hB : 0 ≤ B := (by positivity : 0 ≤ 2*M).trans (le_max_right _ _)
  apply Momentum.profile_of_local (seaSet_measurable a) a.positive hB
  · intro y hy
    have hR := (abs_le.mp (local_residue a hK hy)).2
    change VarianceArea.periodic (seaSet g) y ≤ _
    calc
      _ ≤ width (normals σ S) y + M*‖y‖^2 := by linarith
      _ ≤ σ.real univ * ‖y‖ + M*(r*‖y‖) := add_le_add (width_bound y)
        (mul_le_mul_of_nonneg_left
          (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)) hM)
      _ = (σ.real univ+M*r)*‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · intro b hb y hy
    let p := VarianceArea.periodic (seaSet g)
    let τ := normals σ S
    have hb₀ : 0 < b := zero_lt_one.trans_le hb
    have hb_inv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    have hy' : ‖b⁻¹ • y‖ ≤ r := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hb₀.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb_inv).trans hy
    have hR₁ : |p y-width τ y| ≤ M*‖y‖^2 := local_residue a hK hy
    have hR₂ : |p (b⁻¹ • y)-width τ (b⁻¹ • y)| ≤ M*‖b⁻¹ • y‖^2 := local_residue a hK hy'
    change |b*p (b⁻¹ • y)-p y| ≤ B*‖y‖^2
    calc
      _ = |b*(p (b⁻¹ • y)-width τ (b⁻¹ • y)) - (p y-width τ y)| := by
        rw [scale τ y (inv_nonneg.mpr hb₀.le)]
        congr 1
        field_simp
        ring
      _ ≤ b*|p (b⁻¹ • y)-width τ (b⁻¹ • y)| + |p y-width τ y| := by
        simpa only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hb₀.le] using
          abs_sub_le (b*(p (b⁻¹ • y)-width τ (b⁻¹ • y))) 0 (p y-width τ y)
      _ ≤ b*(M*‖b⁻¹ • y‖^2)+M*‖y‖^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hR₂ hb₀.le) hR₁
      _ = b⁻¹*(M*‖y‖^2)+M*‖y‖^2 := by
        rw [norm_smul_of_nonneg (inv_nonneg.mpr hb₀.le)]
        field_simp
      _ ≤ (2*M)*‖y‖^2 := by
        have h := mul_le_of_le_one_left (mul_nonneg hM (sq_nonneg ‖y‖)) hb_inv
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

include a in
theorem projection (hK : 2 ≤ K) : Projection (VarianceArea.periodic (seaSet g)) (normals σ S) := by
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => t * (Continuum.ThresholdBand.cost a * ‖y‖^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const
        (Continuum.ThresholdBand.cost a * ‖y‖^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • y‖ ≤ r := by
    have h : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ d)) := by
      simpa only [zero_smul,id_eq] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).smul
          (tendsto_const_nhds (x := y))
    have h' := h.norm
    rw [norm_zero] at h'
    exact h'.eventually (Iic_mem_nhds a.positive)
  filter_upwards [self_mem_nhdsWithin,small] with t h₀ hs
  change 0 < t at h₀
  have h := local_residue a hK hs
  rw [scale (normals σ S) y h₀.le,norm_smul_of_nonneg h₀.le] at h
  rw [Real.norm_eq_abs,div_sub' h₀.ne',abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
  exact h.trans_eq (by ring)

include a in
theorem profile_and_projection (hK : 2 ≤ K) :
    (∃ B, Profile (Momentum.atoms (seaSet g)) B) ∧
      Projection (VarianceArea.periodic (seaSet g)) (normals σ S) :=
  ⟨profile a hK,projection a hK⟩

variable [Nonempty d] {D : Set (d → ℝ)}
  {ν : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure ν] {M : ℝ}

include a in
theorem averaged_of_model (hK : 2 ≤ K) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (model : Models (Continuum.SpectralBody.angular (Atoms.region D)) ν M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |Rescale.areaInv d L * Surface.average (Symbol.filled (seaSet g)) (ConvexSample.sites bnd L) -
        (leading (normals σ S) ν * log L + VarianceArea.coefficient D (seaSet g) ν (normals σ S))|
        ≤ C/L^(1/3:ℝ) := by
  obtain ⟨B,hB⟩ := profile a hK
  exact TubeExpansion.averaged_of_model op bnd (seaSet_measurable a) hB model (projection a hK)

include a in
theorem smooth_averaged (hK : 2 ≤ K) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (Atoms.region D)) :
    ∃ ν : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure ν ∧
      (∃ M, Models (Continuum.SpectralBody.angular (Atoms.region D)) ν M) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
        |Rescale.areaInv d L * Surface.average (Symbol.filled (seaSet g)) (ConvexSample.sites bnd L) -
          (leading (normals σ S) ν * log L + VarianceArea.coefficient D (seaSet g) ν (normals σ S))|
          ≤ C/L^(1/3:ℝ) := by
  obtain ⟨B,hB⟩ := profile a hK
  exact TubeExpansion.smooth_averaged op bnd smooth (seaSet_measurable a) hB
    (normals σ S) (projection a hK)

end Lattice.LevelCold
