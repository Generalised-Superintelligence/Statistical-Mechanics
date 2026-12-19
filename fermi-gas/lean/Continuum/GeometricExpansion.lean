module

public import Continuum.TangentMeasure

/-!
# The two coefficients written entirely in terms of losses

The spatial and frequency variables can use different underlying spaces.
Only their translation vectors need to be in the same Euclidean space.
This permits the momentum loss to wrap around a period.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.CauchyPair Continuum.PairedExpansion Continuum.TangentMeasure
namespace Continuum.GeometricExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K M L : ℝ}
variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
variable {f g : E → ℝ}

def Projection (f : E → ℝ) (σ : Measure (Sphere E)) :=
  ∀ y : E, Tendsto (fun t : ℝ => f (t • y) / t) (𝓝[>] 0) (𝓝 (width σ y))

def part (f : E → ℝ) (σ : Measure (Sphere E)) (y : E) :=
  finitePart (fun t : ℝ => f (t • y)) (width σ y)

def leading (σ τ : Measure (Sphere E)) := factor * slope σ τ

def constant (f g : E → ℝ) (σ τ : Measure (Sphere E)) :=
  factor * ((∫ u, part g τ (u:E) ∂σ) + (∫ v, part f σ (v:E) ∂τ) -
    AngleTerm.penalty σ τ)

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [BorelSpace E] [IsFiniteMeasure σ] [IsFiniteMeasure τ] in
theorem identity (a : ∀ x, deficit μ x = f x) (b : ∀ x, deficit ν x = g x) :
    prediction μ ν σ τ L = leading σ τ * log L + constant f g σ τ := by
  rw [← funext a,← funext b]
  unfold prediction leading constant
  rw [mul_add,← mul_assoc]
  rfl

omit [IsFiniteMeasure μ] [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure σ] in
theorem representation (a : ∀ x, deficit μ x = f x) (s : Projection f σ) :
    Represents μ σ := by
  rw [← funext a] at s
  exact s

variable [Nontrivial E]

theorem exists_projection (a : ∀ x, deficit μ x = f x) (h : Profile μ K) :
    ∃ ρ : Measure (Sphere E), IsFiniteMeasure ρ ∧ Projection f ρ := by
  rw [← funext a]
  exact existence h

theorem coefficients (a : ∀ x, deficit μ x = f x) (b : ∀ x, deficit ν x = g x)
    (h : Profile μ K) (k : Profile ν M) (s : Projection f σ) (t : Projection g τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |value μ ν L - (leading σ τ * log L + constant f g σ τ)| ≤ C / L^(1/3:ℝ) := by
  obtain ⟨C,p,w⟩ := formula h k (representation a s) (representation b t)
  exact ⟨C,p,fun L u => by rw [← identity a b]; exact w L u⟩

end Continuum.GeometricExpansion
