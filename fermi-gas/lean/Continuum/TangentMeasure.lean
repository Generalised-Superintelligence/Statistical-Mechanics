module

public import Continuum.NormalMeasure

/-!
# Reading an expansion from the directional losses

The only identifying property of the angular measure is its projection
formula. Thus the same result applies to any representation supplied
by geometry, without choosing a subsequence of frequencies.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.CauchyPair Continuum.PairedExpansion
namespace Continuum.TangentMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K M L : ℝ}
variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def Represents (μ : Measure E) (σ : Measure (Sphere E)) :=
  ∀ y : E, Tendsto (fun t : ℝ => deficit μ (t • y) / t) (𝓝[>] 0) (𝓝 (width σ y))

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem represents (h : Models μ σ K) : Represents μ σ := by
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z : Tendsto (fun t : ℝ => K*‖y‖^2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul (K*‖y‖^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin] with t p
  change 0 < t at p
  have s := h.residue (t • y)
  rw [scale σ _ p.le,norm_smul_of_nonneg p.le] at s
  rw [Real.norm_eq_abs,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  exact s.trans_eq (by ring)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] [IsFiniteMeasure σ] in
theorem same_width {ρ : Measure (Sphere E)} (a : Represents μ σ) (b : Represents μ ρ) :
    width σ = width ρ := funext fun y => tendsto_nhds_unique (a y) (b y)

variable [Nontrivial E]

theorem existence (h : Profile μ K) :
    ∃ σ : Measure (Sphere E), IsFiniteMeasure σ ∧ Represents μ σ := by
  obtain ⟨σ,a,m⟩ := NormalMeasure.exists_model h
  exact ⟨σ,a,represents m⟩

omit [IsFiniteMeasure σ] in
theorem models (h : Profile μ K) (s : Represents μ σ) : Models μ σ K := by
  obtain ⟨ρ,_,m⟩ := NormalMeasure.exists_model h
  refine ⟨h.nonneg,h.shift,fun y => ?_⟩
  rw [same_width s (represents m)]
  exact m.residue y

theorem formula (h : Profile μ K) (k : Profile ν M) (s : Represents μ σ) (t : Represents ν τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |value μ ν L - prediction μ ν σ τ L| ≤ C / L^(1/3:ℝ) :=
  PairedExpansion.expansion (models h s) (models k t)

end Continuum.TangentMeasure
