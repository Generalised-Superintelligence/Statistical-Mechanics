module

public import Continuum.FourierDuality
public import Continuum.EntropyGap
public import Continuum.TraceExpansion

/-!
# Fluctuation bounds for the continuum entropy

The same error constant works for every positive order in the
lower bound. Above order one a scalar comparison also gives
the correct order of growth from above for convex bodies.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
open Continuum.FourierTrace
open Continuum.FermiSpectrum Continuum.SpectralAction Continuum.Renyi
open Continuum.RenyiTrace Continuum.Directions Continuum.VarianceArea
namespace Continuum.EntropyGrowth

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable {d : volume D < ⊤} {g : volume Γ < ⊤}
variable {f : ℝ → ℝ} {α : ℝ}

theorem compare (a : MeasurableSet D) (bd : Bornology.IsBounded D)
    (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ)
    {r : ℝ} (p : 0 < α) (q : Measures (D := D) (Γ := Γ)
      bd.measure_lt_top bg.measure_lt_top (entropy α) r) :
    variance D Γ ≤ r ∧ (1 < α → r ≤ 4*α/(α-1) * variance D Γ) := by
  obtain ⟨s⟩ := exists_decomposition a bd m bg
  have h := sum_eq s q
  have k := FermiSpectrum.count s a m
  exact ⟨hasSum_le (fun i => EntropyGap.variance p (s.interval i)) k h,
    fun l => hasSum_le (fun i => EntropyGap.upper l (s.interval i)) h (k.mul_left _)⟩

variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

theorem bounds [Nontrivial E] (cd : Convex ℝ D) (od : IsOpen D)
    (bd : Bornology.IsBounded D) (nd : D.Nonempty)
    (cg : Convex ℝ Γ) (og : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ng : Γ.Nonempty)
    (s : Normals D σ) (t : Normals Γ τ) :
    0 < logarithmic σ τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ α : ℝ, 0 < α →
      ∃ r : ℝ, Measures (D := R • D) (Γ := Γ) (TraceExpansion.finite bd R)
        bg.measure_lt_top (entropy α) r ∧
        logarithmic σ τ * log R + coefficient D Γ σ τ - C / R^(1/3:ℝ) ≤
          R / R ^ Module.finrank ℝ E * r ∧
        (1 < α → R / R ^ Module.finrank ℝ E * r ≤ 4*α/(α-1) *
          (logarithmic σ τ * log R + coefficient D Γ σ τ + C / R^(1/3:ℝ))) := by
  obtain ⟨z,C,c,u⟩ := VarianceArea.expansion cd od nd bd cg og bg ng s t
  refine ⟨z,C,c,fun R h l hl => ?_⟩
  have m := od.measurableSet.const_smul₀ R
  obtain ⟨r,q,_⟩ := exists_unique m (bd.smul₀ R) og.measurableSet bg hl
  obtain ⟨v,w⟩ := compare m (bd.smul₀ R) og.measurableSet bg hl q
  have b := abs_le.mp (u R h)
  unfold NumberVariance.normalized at b
  have d : 0 ≤ R / R ^ Module.finrank ℝ E := by
    have : 0 < R := by linarith
    positivity
  refine ⟨r,q,le_trans ?_ (mul_le_mul_of_nonneg_left v d),fun a => ?_⟩
  · linarith only [b.1]
  refine le_trans (mul_le_mul_of_nonneg_left (w a) d) ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (sub_nonneg.mpr a.le))
  linarith only [b.2]

end Continuum.EntropyGrowth
