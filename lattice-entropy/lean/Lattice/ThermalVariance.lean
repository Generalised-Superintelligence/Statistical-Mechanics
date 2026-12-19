module

public import Lattice.WarmShift

/-!
# From a local translation estimate to the thermal variance trace

The bound holds for every sufficiently large size simultaneously
for all shifts, occupations and reference measures satisfying the
same short-distance estimate. The reference may depend on the
temperature, without any comparison of temperature and size.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular Lattice.Wrapped Lattice.Momentum
open Continuum.Directions Continuum.GeometricExpansion
open Continuum.WarmComparison Continuum.ReferenceMoment Continuum.ThermalPair
open Continuum.FirstVariation
namespace Lattice.ThermalVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
variable {σ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure σ]
  {ρ : Measure (EuclideanSpace ℝ d)} [IsFiniteMeasure ρ] {K M R : ℝ}

def prediction (D : Set (d → ℝ)) (a : UnitAddTorus d → ℝ)
    (ρ : Measure (EuclideanSpace ℝ d)) (R : ℝ) :=
  (∫ x, variation volume (region D) x ∂spectrum a) +
  Continuum.RayReference.evaluate ρ (fun x => R*loss volume (region D) (R⁻¹ • x) -
    variation volume (region D) x)

variable [Nonempty d]
variable (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
include cv op bnd ne

omit [Nonempty d] [IsFiniteMeasure σ] in
theorem model (w : Continuum.VarianceArea.Normals (region D) σ) :
    ∃ M, Models (angular (region D)) σ M := by
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  have v := (Continuum.VarianceArea.projection_iff (Atoms.convex cv) (Atoms.opened op)
    f (Atoms.nonempty ne)).mpr w
  obtain ⟨C,h⟩ := Continuum.ConvexSpectrum.profile (Atoms.convex cv) (Atoms.opened op) f
    (Atoms.nonempty ne)
  refine ⟨C,⟨h.nonneg,h.shift,fun y => ?_⟩⟩
  have k : Tendsto (fun a : ℝ => a * deficit (angular (region D)) (a⁻¹ • y))
      atTop (𝓝 (width σ y)) := by
    have l := (v y).comp tendsto_inv_atTop_nhdsGT_zero
    simpa only [Function.comp_def,div_inv_eq_mul,mul_comm,
      deficit_eq (Atoms.opened op).measurableSet f] using l
  rw [abs_sub_comm]
  apply le_of_tendsto ((k.sub_const _).abs)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with a p
  exact h.cancel a p y

omit [Nonempty d] cv ne [IsFiniteMeasure ρ] [IsFiniteMeasure σ] in
theorem formula (w : Continuum.VarianceArea.Normals (region D) σ) :
    forecast (spectrum a) ρ (angular (region D)) σ R = prediction D a ρ R := by
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  unfold forecast prediction Continuum.MomentLimit.moment correction Continuum.MomentLimit.error
  simp only [w _, deficit_eq (Atoms.opened op).measurableSet f]

theorem averaged (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a : UnitAddTorus d → ℝ, Occupation a →
      ∀ (ρ : Measure (EuclideanSpace ℝ d)) [IsFiniteMeasure ρ],
      Template (spectrum a) ρ K →
        |areaInv d R * Surface.average a (sites bnd R) - prediction D a ρ R| ≤
          C / R^(1/3:ℝ) := by
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨σ,_,w⟩ := Continuum.VarianceArea.existence (Atoms.convex cv) (Atoms.opened op)
    f (Atoms.nonempty ne)
  obtain ⟨_,n⟩ := model cv op bnd ne w
  obtain ⟨_,q⟩ := Continuum.PositiveLoss.coercive (Atoms.opened op)
    (Atoms.bounded bnd) (Atoms.nonempty ne)
  obtain ⟨C,c,r⟩ := Continuum.ThermalPair.uniform (3*K) n
  refine ⟨C,c,fun R p a ha ρ _ y => ?_⟩
  let _ := Atoms.finite ha
  rw [average_eq op bnd ha (zero_lt_one.trans_le p),← formula op bnd w]
  exact r _ _ (Continuum.ReferenceMoment.valid y n q) R p

theorem uniform (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ a : UnitAddTorus d → ℝ, Occupation a →
      ∀ (ρ : Measure (EuclideanSpace ℝ d)) [IsFiniteMeasure ρ],
      Template (spectrum a) ρ K → ∀ θ ∈ unitCell,
        |areaInv d R * excess a (sites bnd R θ) - prediction D a ρ R| ≤
          C / R^(1/3:ℝ) := by
  obtain ⟨B,b,u⟩ := averaged cv op bnd ne K
  obtain ⟨C,c,h⟩ := WarmShift.sampling cv op bnd ne (3*K)
  refine ⟨C+B,add_nonneg c b,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with R p g
  intro a ha ρ _ y θ ht
  let _ := Atoms.finite ha
  rw [add_div]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (g a ha (measured y) θ ht) (u R p a ha ρ y))

end Lattice.ThermalVariance
