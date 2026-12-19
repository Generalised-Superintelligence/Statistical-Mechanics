module

public import Continuum.IntervalValue
public import Continuum.SmoothFormula

/-!
# The explicit area term for the continuum Fermi gas
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal Real
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.ProjectedArea (half)
open Continuum.GraphArea (area)
open Continuum.AngleTerm (cosine)
open Continuum.Directions (Sphere)
open Continuum.GeometricExpansion (part)
open Continuum.Dilation (loss)
open Continuum.Renyi (entropy)
open Continuum.ChordEntropy (paperConstant b)
namespace Continuum.SmoothEntropy

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Window E} {α : ℝ} {n : ℕ}
variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}

/-- The two integrals of the directional finite part, with the same
unit cutoff in position and frequency. -/
def rays (A : Partition S) (G : Partition T) :=
  (∫ v, part (loss volume D.region) (half A) (v:E) ∂(area G)) +
  (∫ u, part (loss volume Γ.region) (half G) (u:E) ∂(area A))

def angular (A : Partition S) (G : Partition T) (α L : ℝ) :=
  ∫ u, (∫ v, cosine v u * (b α * Real.log L + paperConstant α -
    2*b α + b α * Real.log (cosine v u)) ∂(area G)) ∂(area A)

def prediction (A : Partition S) (G : Partition T) (n : ℕ) (α L : ℝ) :=
  ((2*π)^n)⁻¹ * b α / 2 * rays A G +
  ((2*π)^n)⁻¹ / 4 * angular A G α L

private theorem factor (A : Partition S) (f : Sphere E → ℝ) :
    (∫ u, f u ∂(half A)) = (1/2) * ∫ u, f u ∂(area A) := by
  rw [half,integral_smul_measure,smul_eq_mul]
  norm_num

/-- Theorem 1. Both graph partitions may be chosen arbitrarily. -/
theorem theorem_one (A : Partition S) (G : Partition T)
    (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      |Band.trace (scale D L) Γ (entropy α) / L^n - prediction A G n α L| ≤ C * L^(-ε) := by
  obtain ⟨ε,C,e,c,m⟩ := SmoothFormula.expansion A G p s h d (IntervalValue.explicit p)
  refine ⟨ε,C,e,c,?_⟩
  filter_upwards [m] with L l
  refine le_trans (le_of_eq ?_) l
  congr 2
  unfold prediction rays angular
  simp_rw [factor,integral_const_mul]
  ring

/-- The formula for the unique Hilbert-space trace, with no choice of
eigenbasis or boundary charts in the hypotheses. -/
theorem operator (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ (S : Finset (Patch D.region)) (T : Finset (Patch Γ.region))
      (A : Partition S) (G : Partition T) (ε C : ℝ),
      0 < ε ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      let M := RenyiTrace.Measures (Band.finite (scale D L)) (Band.finite Γ) (entropy α)
      (∃! t : ℝ, M t) ∧
        ∀ t : ℝ, M t → |t / L^n - prediction A G n α L| ≤ C * L^(-ε) := by
  obtain ⟨S,⟨A⟩⟩ := GraphVariance.chart (D := D) s
  obtain ⟨T,⟨G⟩⟩ := GraphVariance.chart (D := Γ) h
  obtain ⟨ε,C,e,c,m⟩ := theorem_one A G p s h d
  refine ⟨S,T,A,G,ε,C,e,c,?_⟩
  filter_upwards [m] with L l
  have u := RenyiTrace.exists_unique (scale D L).measurable (scale D L).bounded
    Γ.measurable Γ.bounded p
  refine ⟨u,fun t w => ?_⟩
  rwa [u.unique w (Band.measured (scale D L) Γ (Renyi.admissible p))]

#print axioms theorem_one
#print axioms operator

end Continuum.SmoothEntropy
