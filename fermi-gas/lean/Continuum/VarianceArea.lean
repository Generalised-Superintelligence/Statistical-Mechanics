module

public import Continuum.GeometricExpansion

/-!
# Area coefficient of the continuum number variance

For an open convex body the measure on directions represents the first
variation of its translation loss. Any measure satisfying this projection
formula gives the same expansion. The power bound holds down to scale one.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.GeometricExpansion Continuum.SpectralBody Continuum.Dilation
open Continuum.FirstVariation Continuum.CountKernel Continuum.NumberVariance
namespace Continuum.VarianceArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def Normals (D : Set E) (σ : Measure (Sphere E)) :=
  ∀ y : E, variation volume D y = width σ y

def coefficient (D Γ : Set E) (σ τ : Measure (Sphere E)) :=
  unitMass E * GeometricExpansion.constant (loss volume Γ) (loss volume D) τ σ

def logarithmic (σ τ : Measure (Sphere E)) := unitMass E * leading τ σ

variable (cd : Convex ℝ D) (od : IsOpen D) (fd : volume D < ⊤) (nd : D.Nonempty)
include cd od fd nd

omit [IsFiniteMeasure σ] in
theorem projection_iff : Projection (loss volume D) σ ↔ Normals D σ := by
  obtain ⟨x,hx⟩ := nd
  have l := BodyRays.directional_limit cd od fd hx
  exact ⟨fun h y => tendsto_nhds_unique (l y) (h y),fun h y => h y ▸ l y⟩

variable [Nontrivial E]

theorem existence : ∃ ρ : Measure (Sphere E), IsFiniteMeasure ρ ∧ Normals D ρ := by
  let _ := spectral od.measurableSet fd
  obtain ⟨_,q⟩ := ConvexSpectrum.profile cd od fd nd
  obtain ⟨ρ,h,w⟩ := exists_projection (deficit_eq od.measurableSet fd) q
  exact ⟨ρ,h,(projection_iff cd od fd nd).mp w⟩

omit fd in
theorem expansion (bd : Bornology.IsBounded D)
    (cg : Convex ℝ Γ) (og : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ng : Γ.Nonempty)
    (s : Normals D σ) (t : Normals Γ τ) :
    0 < logarithmic σ τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |normalized D Γ R - (logarithmic σ τ * log R + coefficient D Γ σ τ)| ≤ C / R^(1/3:ℝ) := by
  have d : volume D < ⊤ := bd.measure_lt_top
  have g : volume Γ < ⊤ := bg.measure_lt_top
  let _ := spectral od.measurableSet d
  let _ := spectral og.measurableSet g
  obtain ⟨_,k⟩ := ConvexSpectrum.profile cd od d nd
  obtain ⟨_,l⟩ := ConvexSpectrum.profile cg og g ng
  obtain ⟨C,q,h⟩ := coefficients (deficit_eq og.measurableSet g) (deficit_eq od.measurableSet d)
    l k ((projection_iff cg og g ng).mpr t) ((projection_iff cd od d nd).mpr s)
  obtain ⟨_,z⟩ := PositiveLoss.coercive od bd nd
  obtain ⟨_,w⟩ := PositiveLoss.coercive og bg ng
  have a := FirstMoment.strict z w q h
  have n : 0 < unitMass E := by unfold unitMass; positivity
  refine ⟨mul_pos n a,unitMass E*C,mul_nonneg n.le q,fun R r => ?_⟩
  rw [formula_normalized od.measurableSet d og.measurableSet g (zero_lt_one.trans_le r),
    logarithmic,coefficient,mul_assoc,← mul_add,← mul_sub,abs_mul,abs_of_pos n,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h R r) n.le

end Continuum.VarianceArea
