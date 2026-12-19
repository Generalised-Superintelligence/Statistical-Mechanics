module

public import Continuum.PacketSeries
public import Continuum.ResponseTransfer

/-!
# Uniform control of products of directional selectors
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.RowOperator (Family)
open Continuum.HilbertRows (Rows)
open Continuum.FourierRows (wave phase)
open Continuum.FourierTrace (transform)
open Continuum.Band (Window Dom kernel)
open Continuum.CompressionPair (pull push)
open Continuum.SpatialMask (mask)
open Continuum.PhaseModulation (shift)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec weightOf)
open Continuum.DressedProjection (Solves Separates)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WindowHessian (current overlap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.PlaneRows (fourier plane projection radius expectation)
open Continuum.ShiftedBand (mode Shell)
open Metric
open Continuum.PlaneShell (Covers skin)
open Continuum.PacketBound (Small budget)
open Continuum.PlaneExpectation (test)
open Continuum.PacketProducts (Bound)
open Continuum.DirectionalCut (freq profile norm_freq phase_eq sampled)
open scoped FourierTransform SchwartzMap
namespace Continuum.PacketSwitch

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def Can (D : Window E) (f : E → ℝ) :=
  ∃ (T : Dom D →L[ℂ] Dom D) (A : ℝ), Acts T (fun x => ↑(f x)) ∧ Bound T A

variable {D : Window E} {f g : E → ℝ}

theorem unit (D : Window E) : Can D (fun _ => 1) := by
  refine ⟨1,1,?_,PacketProducts.unit D⟩
  simp only [Complex.ofReal_one]
  exact Multipliers.one

theorem complement (a : Can D f) : Can D (fun x => 1-f x) := by
  obtain ⟨T,A,p,q⟩ := a
  refine ⟨1-T,_,?_,PacketProducts.sub (PacketProducts.unit D) q⟩
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  exact Multipliers.sub Multipliers.one p

theorem product (a : Can D f) (b : Can D g) : Can D (fun x => f x*g x) := by
  obtain ⟨T,A,p,q⟩ := a
  obtain ⟨U,B,d,e⟩ := b
  refine ⟨T*U,_,?_,PacketProducts.product q e⟩
  simp only [Complex.ofReal_mul]
  exact Multipliers.product p d

theorem finite {ι : Type*} (s : Finset ι) {a : ι → E → ℝ}
    (h : ∀ i ∈ s, Can D (a i)) : Can D (fun x => ∏ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using unit D
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact product (h _ (Finset.mem_insert_self ..)) (ih fun j e => h j (Finset.mem_insert_of_mem e))

theorem bump {t : ℝ} (b : ContDiffBump t) (a : E)
    (h : b.rOut+|t| ≤ 1/2) (n : ∀ x ∈ D.region, |⟪a,x⟫_ℝ| ≤ 1/4) :
    Can D (fun x => b ⟪a,x⟫_ℝ) := by
  let f (x : E) := b ⟪a,x⟫_ℝ
  have m : Measurable f := (b.continuous.comp (continuous_const.inner continuous_id)).measurable
  have z (x : E) : ‖(↑(f x):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  obtain ⟨T,u⟩ := Multipliers.exists_map (volume.restrict D.region)
    (Complex.continuous_ofReal.measurable.comp m) z
  let c (i : ℤ) := 𝓕 (profile b) i
  have l : Summable fun i : ℤ => ‖c i‖*(1+‖freq a i‖) := by
    simp_rw [norm_freq]
    simpa only [Real.rpow_one] using SampleDecay.weighted (𝓕 (profile b)) zero_lt_one
      (show 0 ≤ 2*Real.pi*‖a‖ by positivity)
  have j (i : ℤ) : Acts (mode D (freq a i)) (phase (freq a i)) :=
    PhaseModulation.action (freq a i)
  have s : HasSum (fun i : ℤ => c i • mode D (freq a i)) T := by
    refine MultiplierSeries.sum j u (SampleDecay.absolute (𝓕 (profile b)))
      (fun i x => (FourierRows.phase_norm _ _).le) ?_
    filter_upwards [ae_restrict_mem D.measurable] with x w
    simp_rw [phase_eq]
    exact sampled b h (n x w)
  exact ⟨T,_,u,PacketSeries.series s l.hasSum⟩

end Continuum.PacketSwitch
