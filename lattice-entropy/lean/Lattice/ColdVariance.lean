module

public import Lattice.TubeAbsolute
public import Lattice.SiteTraceMatrix
public import Lattice.ShiftTraceMean
public import Lattice.LayerTransfer

/-!
# The explicit cold variance prediction for chosen graph partitions

The surface measures are supplied by the chosen graph partitions of
the spatial region and the momentum sea in cycles. The latter measure
is converted from cycles to angular coordinates in the torus
translation loss. The periodic finite part retains all torus returns.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace ENNReal
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Lattice.Wrapped (block)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Cosine Continuum.Directions Continuum.GeometricExpansion
open Continuum.ScaleSpectrum Continuum.SpectralBody Continuum.LocalProfile
namespace Lattice.ColdVariance

variable {d : Type*} [Fintype d]

variable {D Γ : Set (d → ℝ)}
variable {S : Finset (Patch (region D))} {T : Finset (Patch (region Γ))}

abbrev halfArea {U : Set (EuclideanSpace ℝ d)} {V : Finset (Patch U)} (A : Partition V) :
    Measure (Sphere (EuclideanSpace ℝ d)) :=
  (2:ℝ≥0∞)⁻¹ • Continuum.GraphArea.area A

instance halfArea_finite {U : Set (EuclideanSpace ℝ d)} {V : Finset (Patch U)}
    (A : Partition V) : IsFiniteMeasure (halfArea A) := by
  refine ⟨?_⟩
  rw [halfArea,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by norm_num)) (measure_lt_top _ _)

def prediction (A : Partition S) (G : Partition T) (b : d → ℝ) (L : ℝ) : ℝ :=
  leading (TubeSea.angularNormals (halfArea G)) (halfArea A) * Real.log L +
    Lattice.VarianceArea.coefficient D (block b Γ) (halfArea A) (TubeSea.angularNormals (halfArea G))

theorem logarithmic_cycles (A : Partition S) (G : Partition T) :
    leading (TubeSea.angularNormals (halfArea G)) (halfArea A) =
      (1/Real.pi^2) * Continuum.CauchyPair.slope (halfArea A) (halfArea G) := by
  unfold leading Continuum.CauchyPair.factor
  have h : Continuum.CauchyPair.slope (TubeSea.angularNormals (halfArea G)) (halfArea A) =
      (2*Real.pi)⁻¹ * Continuum.CauchyPair.slope (halfArea G) (halfArea A) := by
    unfold Continuum.CauchyPair.slope TubeSea.angularNormals
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  rw [h,Continuum.AngleTerm.symmetry (halfArea G) (halfArea A)]
  field_simp [Real.pi_ne_zero]

theorem prediction_cycles (A : Partition S) (G : Partition T) (b : d → ℝ) (L : ℝ) :
    prediction A G b L =
      (1/Real.pi^2) * Continuum.CauchyPair.slope (halfArea A) (halfArea G) * Real.log L +
        Lattice.VarianceArea.coefficient D (block b Γ) (halfArea A)
          (TubeSea.angularNormals (halfArea G)) := by
  rw [prediction,logarithmic_cycles]

theorem chosen_model (A : Partition S) (opD : IsOpen D) (bdD : Bornology.IsBounded D)
    (smD : Smooth (region D)) :
    ∃ M : ℝ, Models (angular (region D)) (halfArea A) M := by
  let W : Continuum.Band.Window (EuclideanSpace ℝ d) :=
    ⟨region D,(Atoms.opened opD).measurableSet,Atoms.bounded bdD⟩
  exact Continuum.ProjectedArea.models (D := W) A smD

theorem chosen_sea (G : Partition T) {b : d → ℝ} {r : ℝ}
    (h : Momentum.Interior b Γ r) (hr : 0 < r) (opΓ : IsOpen Γ)
    (bdΓ : Bornology.IsBounded Γ) (smΓ : Smooth (region Γ)) :
    (∃ B : ℝ, Profile (Momentum.atoms (block b Γ)) B) ∧
      Projection (Lattice.VarianceArea.periodic (block b Γ)) (TubeSea.angularNormals (halfArea G)) := by
  have m := Wrapped.measurable b opΓ.measurableSet
  let _ : IsFiniteMeasure (Momentum.atoms (block b Γ)) := Atoms.finite (sea m)
  obtain ⟨M,model⟩ := chosen_model G opΓ bdΓ smΓ
  have profile := Continuum.MomentLimit.profile model
  have near : Near (angular (region Γ)) (2*M) r :=
    ⟨profile.nonneg,hr,fun x _ => Continuum.ScaleSpectrum.bound profile x,
      fun a p x _ => profile.cancel a p x⟩
  have comparison := Lattice.Momentum.comparison h hr opΓ.measurableSet bdΓ.measure_lt_top
  obtain ⟨B,hB⟩ := extend (transfer near (by positivity : 0 ≤ (2*Real.pi)⁻¹) comparison
      (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))) (Lattice.Momentum.subadditive m)
  refine ⟨⟨B,hB⟩,?_⟩
  intro y
  rw [TubeSea.angularWidth]
  have rep := Continuum.TangentMeasure.represents model ((2*Real.pi)⁻¹ • y)
  apply rep.congr'
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • y‖ ≤ r := by
    have s : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ d)) := by
      simpa only [zero_smul,id_eq] using
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0)).smul (tendsto_const_nhds (x := y))
    have q := s.norm
    rw [norm_zero] at q
    exact q.eventually (Iic_mem_nhds hr)
  filter_upwards [small] with t ht
  rw [smul_comm t ((2*Real.pi)⁻¹),← comparison _ ht, Momentum.atoms,Wrapped.loss_eq m]
  rfl

theorem variance_mean (opD : IsOpen D) (bdD : Bornology.IsBounded D)
    {Ω : Set (UnitAddTorus d)} (m : MeasurableSet Ω) {L : ℝ} (p : 0 < L) :
    ShiftTrace.mean (SiteTrace.trace (sea m) LayerTransfer.variance) (sites bdD L) =
      Surface.average (filled Ω) (sites bdD L) := by
  let q := TubeAbsolute.real_shift_mean (L • D) (opD.smul₀ p.ne').measurableSet
    (bdD.smul₀ L).measure_lt_top (sites bdD L) (sampled bdD L) m
  rw [TubeAbsolute.projector_mean_eq,← q.2]
  unfold ShiftTrace.mean
  apply setIntegral_congr_fun ShiftTrace.cell_measurable
  intro θ _
  exact SiteTrace.trace_variance (sea m) _

theorem trace_variance {Ω : Set (UnitAddTorus d)} (m : MeasurableSet Ω)
    (B : Finset (d → ℤ)) :
    SiteTrace.trace (sea m) LayerTransfer.variance B = varianceTrace (coeff (filled Ω)) B :=
  SiteTrace.trace_variance (sea m) B

variable [Nonempty d]

/-- The prescribed half-area measures give the mean variance with a
power error uniformly for all real scales at least one. -/
theorem mean_bound (A : Partition S) (G : Partition T) {b : d → ℝ} {r : ℝ}
    (opD : IsOpen D) (bdD : Bornology.IsBounded D) (smD : Smooth (region D))
    (h : Momentum.Interior b Γ r) (hr : 0 < r) (opΓ : IsOpen Γ)
    (bdΓ : Bornology.IsBounded Γ) (smΓ : Smooth (region Γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * ShiftTrace.mean (SiteTrace.trace
        (sea (Wrapped.measurable b opΓ.measurableSet)) LayerTransfer.variance) (sites bdD L) -
        prediction A G b L| ≤ C/L^(1/3:ℝ) := by
  obtain ⟨M,hM⟩ := chosen_model A opD bdD smD
  obtain ⟨⟨K,hK⟩,p⟩ := chosen_sea G h hr opΓ bdΓ smΓ
  obtain ⟨C,c,H⟩ := TubeExpansion.averaged_of_model opD bdD
    (Wrapped.measurable b opΓ.measurableSet) hK hM p
  refine ⟨C,c,fun L l => ?_⟩
  rw [variance_mean opD bdD (Wrapped.measurable b opΓ.measurableSet) (zero_lt_one.trans_le l)]
  exact H L l

theorem mean_limit (A : Partition S) (G : Partition T) {b : d → ℝ} {r : ℝ}
    (opD : IsOpen D) (bdD : Bornology.IsBounded D) (smD : Smooth (region D))
    (h : Momentum.Interior b Γ r) (hr : 0 < r) (opΓ : IsOpen Γ)
    (bdΓ : Bornology.IsBounded Γ) (smΓ : Smooth (region Γ)) :
    Tendsto (fun L : ℝ => areaInv d L * ShiftTrace.mean (SiteTrace.trace
      (sea (Wrapped.measurable b opΓ.measurableSet)) LayerTransfer.variance) (sites bdD L) -
      prediction A G b L) atTop (𝓝 0) := by
  obtain ⟨C,c,H⟩ := mean_bound A G opD bdD smD h hr opΓ bdΓ smΓ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have z : Tendsto (fun L : ℝ => C/L^(1/3:ℝ)) atTop (𝓝 0) := by
    have l := (tendsto_rpow_neg_atTop (show 0 < (1/3:ℝ) by norm_num)).const_mul C
    rw [mul_zero] at l
    apply l.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    simp only [Real.rpow_neg (zero_le_one.trans hL),div_eq_mul_inv]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ z
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  rw [Real.norm_eq_abs]
  exact H L hL

/-- The variance has the same two-term prediction in mean absolute
deviation over the entire shift cell. -/
theorem absolute_bound (A : Partition S) (G : Partition T) {b : d → ℝ} {r : ℝ}
    (opD : IsOpen D) (bdD : Bornology.IsBounded D) (smD : Smooth (region D))
    (h : Momentum.Interior b Γ r) (hr : 0 < r) (opΓ : IsOpen Γ)
    (bdΓ : Bornology.IsBounded Γ) (smΓ : Smooth (region Γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∫ θ in unitCell, |areaInv d L * SiteTrace.trace
        (sea (Wrapped.measurable b opΓ.measurableSet)) LayerTransfer.variance (sites bdD L θ) -
        prediction A G b L|) ≤ C/L^(1/4:ℝ) := by
  obtain ⟨M,hM⟩ := chosen_model A opD bdD smD
  obtain ⟨⟨K,hK⟩,p⟩ := chosen_sea G h hr opΓ bdΓ smΓ
  obtain ⟨C,c,H⟩ := TubeAbsolute.smooth_geometric_absolute D opD bdD smD
    (halfArea A) (TubeSea.angularNormals (halfArea G)) hM
      (Wrapped.measurable b opΓ.measurableSet) hK p
  refine ⟨C,c,fun L l => ?_⟩
  calc
    _ = ∫ θ in unitCell, |areaInv d L * varianceTrace (coeff (filled (block b Γ)))
        (sites bdD L θ) - prediction A G b L| := by
      apply setIntegral_congr_fun ShiftTrace.cell_measurable
      intro θ _
      exact congrArg (fun x : ℝ => |areaInv d L*x-prediction A G b L|)
        (trace_variance (Wrapped.measurable b opΓ.measurableSet) (sites bdD L θ))
    _ ≤ _ := H L l

#print axioms mean_limit
#print axioms absolute_bound

end Lattice.ColdVariance
