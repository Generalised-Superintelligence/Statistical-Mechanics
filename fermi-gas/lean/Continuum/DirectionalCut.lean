module

public import Continuum.SampleDecay
public import Continuum.SwitchFunctions
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Directional cutoffs from one-dimensional Poisson summation
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.Band (Window Dom)
open Continuum.Multipliers (Acts)
open Continuum.BoundaryControl (Controls)
open scoped Classical
open Continuum.SwitchFunctions (Good)
open Continuum.FourierRows (phase)
open Continuum.ShiftedBand (mode)
open scoped FourierTransform SchwartzMap
namespace Continuum.DirectionalCut

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E} {q : ℝ} {f g : E → ℝ}
variable {t : ℝ}

def profile (b : ContDiffBump t) : 𝓢(ℝ, ℂ) :=
  (b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

def freq (a : E) (n : ℤ) := (-(2*Real.pi)*(n:ℝ)) • a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_eq (a x : E) (n : ℤ) :
    phase (freq a n) x = fourier n (↑⟪a,x⟫_ℝ : UnitAddCircle) := by
  rw [fourier_coe_apply,phase,freq,real_inner_smul_left]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_freq (a : E) (n : ℤ) :
    ‖freq a n‖ = 2*Real.pi*‖a‖*|(n:ℝ)| := by
  rw [freq,norm_smul,norm_mul,norm_neg,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  ring

theorem sampled (b : ContDiffBump t) (h : b.rOut+|t| ≤ 1/2) {x : ℝ} (a : |x| ≤ 1/4) :
    HasSum (fun n : ℤ => 𝓕 (profile b) n * fourier n (x : UnitAddCircle)) (↑(b x):ℂ) := by
  apply SampleDecay.periodize (profile b) _ a
  intro y k
  have l : b.rOut ≤ dist y t := by
    rw [Real.dist_eq]
    linarith [abs_sub_abs_le_abs_sub y t]
  change (↑(b y):ℂ) = 0
  rw [b.zero_of_le_dist l,Complex.ofReal_zero]

theorem good (p : 0 < q) (r : q < 1) (b : ContDiffBump t) (a : E)
    (h : b.rOut+|t| ≤ 1/2) (n : ∀ x ∈ D.region, |⟪a,x⟫_ℝ| ≤ 1/4) :
    Good D q (fun x => b ⟪a,x⟫_ℝ) := by
  let f (x : E) := b ⟪a,x⟫_ℝ
  have m : Measurable f := (b.continuous.comp (continuous_const.inner continuous_id)).measurable
  have z (x : E) : ‖(↑(f x):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  obtain ⟨T,u⟩ := Multipliers.exists_map (volume.restrict D.region)
    (Complex.continuous_ofReal.measurable.comp m) z
  let c (i : ℤ) := 𝓕 (profile b) i
  have l : Summable fun i : ℤ => ‖c i‖^q*(1+‖freq a i‖) := by
    simp_rw [norm_freq]
    exact SampleDecay.weighted (𝓕 (profile b)) p (by positivity)
  have j (i : ℤ) : Acts (mode D (freq a i)) (phase (freq a i)) :=
    PhaseModulation.action (freq a i)
  have s : HasSum (fun i : ℤ => c i • mode D (freq a i)) T := by
    refine MultiplierSeries.sum j u (SampleDecay.absolute (𝓕 (profile b)))
      (fun i x => (FourierRows.phase_norm _ _).le) ?_
    filter_upwards [ae_restrict_mem D.measurable] with x w
    simp_rw [phase_eq]
    exact sampled b h (n x w)
  exact ⟨m,fun _ => ⟨b.nonneg,b.le_one⟩,_,T,
    tsum_nonneg (fun i => by positivity),u,BoundaryControl.fourier p r s l⟩

end Continuum.DirectionalCut
