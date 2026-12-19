module

public import Lattice.TubeCriterion

/-!
# Smooth sea strictly inside one period

The local periodic translation loss agrees with its Euclidean loss.
A smooth boundary model on the sea therefore supplies both the global
Fourier profile and its first variation in angular coordinates.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Lattice.VarianceArea Lattice.Momentum
open Lattice.Atoms Lattice.Wrapped
open Continuum.Cosine Continuum.Directions Continuum.GeometricExpansion
open Continuum.ScaleSpectrum Continuum.SpectralBody Continuum.LocalProfile
namespace Lattice.TubeSea

variable {d : Type*} [Fintype d]
variable {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}

/-- A unit turn is 2π radians. The direction measure in the Fourier
normalization is the Euclidean direction measure divided by 2π. -/
def angularNormals (ρ : Measure (Sphere (EuclideanSpace ℝ d))) :=
  ENNReal.ofReal ((2*π)⁻¹) • ρ

instance angularNormals_finite (ρ : Measure (Sphere (EuclideanSpace ℝ d)))
    [IsFiniteMeasure ρ] : IsFiniteMeasure (angularNormals ρ) :=
  ⟨by rw [angularNormals,smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem angularWidth (ρ : Measure (Sphere (EuclideanSpace ℝ d))) (x : EuclideanSpace ℝ d) :
    width (angularNormals ρ) x = width ρ ((2*π)⁻¹ • x) := by
  rw [angularNormals,width,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,Continuum.Directions.scale ρ x (by positivity)]
  rfl

/-- The periodic momentum profile follows from the local Euclidean
smooth-cut model, using the exact loss equality inside the period cell. -/
theorem profile_and_projection
    (h : Interior b Γ r) (hr : 0 < r) (op : IsOpen Γ) (bnd : Bornology.IsBounded Γ)
    (smooth : Continuum.GraphWindow.Smooth (region Γ)) :
    ∃ ρ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure ρ ∧
      (∃ M, Models (angular (region Γ)) ρ M) ∧
      (∃ B, Profile (atoms (block b Γ)) B) ∧
      Projection (periodic (block b Γ)) (angularNormals ρ) := by
  have m := Wrapped.measurable b op.measurableSet
  let _ : IsFiniteMeasure (atoms (block b Γ)) := Atoms.finite (sea m)
  obtain ⟨ρ,fin,M,model⟩ := Lattice.TubeExpansion.smooth_model op bnd smooth
  let _ : IsFiniteMeasure ρ := fin
  have profile := Continuum.MomentLimit.profile model
  have near : Near (angular (region Γ)) (2*M) r :=
    ⟨profile.nonneg,hr,fun x _ => Continuum.ScaleSpectrum.bound profile x,
      fun a p x _ => profile.cancel a p x⟩
  have comparison := Lattice.Momentum.comparison h hr op.measurableSet bnd.measure_lt_top
  obtain ⟨B,hB⟩ := extend (transfer near (by positivity : 0 ≤ (2*π)⁻¹) comparison
      (inv_le_one_of_one_le₀ (by linarith [two_le_pi]))) (Lattice.Momentum.subadditive m)
  refine ⟨ρ,fin,⟨M,model⟩,⟨B,hB⟩,?_⟩
  intro y
  rw [angularWidth]
  have rep := Continuum.TangentMeasure.represents model ((2*π)⁻¹ • y)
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
  rw [smul_comm t ((2*π)⁻¹),← comparison _ ht]
  rw [atoms,loss_eq m]
  rfl

variable [Nonempty d]

/-- Both geometric measures are constructed for smooth spatial and
momentum boundaries, with a strict positive margin inside the period
cube for the momentum sea. No convexity assumption is needed for
either cut. For arbitrary sequences of sizes and shifts, convergence
of the normalized variance after subtracting its predicted logarithm
and finite term is equivalent to the displacement-by-displacement
criterion on the occupied sea's Fourier support. -/
theorem smooth_sea_geometric_iff
    (opD : IsOpen D) (bdD : Bornology.IsBounded D)
    (smD : Continuum.GraphWindow.Smooth (region D))
    (h : Interior b Γ r) (hr : 0 < r) (opΓ : IsOpen Γ) (bdΓ : Bornology.IsBounded Γ)
    (smΓ : Continuum.GraphWindow.Smooth (region Γ))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) :
    ∃ ρ σ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure ρ ∧ IsFiniteMeasure σ ∧
      (∃ M, Models (angular (region Γ)) ρ M) ∧
      (Tendsto (fun n => areaInv d (L n) *
        varianceTrace (coeff (filled (block b Γ))) (sites bdD (L n) (θ n)) -
        (leading (angularNormals ρ) σ * log (L n) +
          coefficient D (block b Γ) σ (angularNormals ρ))) atTop (𝓝 0) ↔
       ∀ h, weight (coeff (filled (block b Γ))) h ≠ 0 →
         Tendsto (fun n => areaInv d (L n) * (crossings (sites bdD (L n) (θ n)) h : ℝ))
           atTop (𝓝 (width σ (vec h)))) := by
  obtain ⟨ρ,finρ,model,⟨B,hB⟩,proj⟩ := profile_and_projection h hr opΓ bdΓ smΓ
  let _ : IsFiniteMeasure ρ := finρ
  obtain ⟨σ,finσ,equiv⟩ := Lattice.TubeCriterion.smooth_geometric_iff opD bdD smD
    (Wrapped.measurable b opΓ.measurableSet) hB (angularNormals ρ) proj large size ht
  exact ⟨ρ,σ,finρ,finσ,model,equiv⟩

#print axioms profile_and_projection
#print axioms smooth_sea_geometric_iff

end Lattice.TubeSea
