module

public import Continuum.MixedReduction
public import Continuum.WindowPower
public import Continuum.RankSum

/-!
# Bounded windows and compression of the Fourier projection
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.FermiSpectrum
open Continuum.GramSeries (quad)
open Continuum.PhaseModulation
open Continuum.PositiveTrace (Spectrum)
open Continuum.RenyiTrace
open Continuum.CutTrace (Represents)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
open Continuum.MixedReduction (Functional)
open Continuum.OrthogonalJoin (embed)
open scoped Pointwise
namespace Continuum.Band

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Window (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] where
  region : Set E
  measurable : MeasurableSet region
  bounded : Bornology.IsBounded region

variable (D Γ Δ : Window E)

abbrev Dom (D : Window E) := Space D.region

theorem finite : volume D.region < ⊤ := D.bounded.measure_lt_top

def kernel := FourierTrace.correlation (finite D) (finite Γ)

theorem exists_spectrum : Nonempty (Decomposition (finite D) (finite Γ)) :=
  exists_decomposition D.measurable D.bounded Γ.measurable Γ.bounded

def data := (exists_spectrum D Γ).some

def trace : Functional := total (data D Γ)

theorem represents : Represents (kernel D Γ) (trace D Γ) := by
  let p := FermiCover.spectrum D.measurable D.bounded Γ.measurable Γ.bounded (data D Γ)
  exact CutTrace.spectrum p ⟨fun i => ((data D Γ).interval i).2,(data D Γ).powers⟩

theorem measured {f : ℝ → ℝ} (p : Renyi.Admissible f) :
    Measures (finite D) (finite Γ) f (trace D Γ f) :=
  RenyiTrace.measured (data D Γ) p

def diff : Window E :=
  ⟨Γ.region \ Δ.region,Γ.measurable.diff Δ.measurable,Γ.bounded.subset sdiff_subset⟩

def union : Window E :=
  ⟨Γ.region ∪ Δ.region,Γ.measurable.union Δ.measurable,Γ.bounded.union Δ.bounded⟩

def move (v : E) : Window E where
  region := {p | p-v ∈ Γ.region}
  measurable := Γ.measurable.preimage (measurable_id.sub_const v)
  bounded := by
    refine (Γ.bounded.vadd v).subset ?_
    intro x hx
    exact ⟨x-v,hx,show v + (x-v) = x by abel⟩

theorem diagonal (f : Dom D) :
    ⟪kernel D Γ f,f⟫_ℂ = Complex.ofReal (∫ p in Γ.region, ‖value f p‖^2) := by
  rw [← PhaseModulation.energy (d := finite Γ) (g := finite D),quad]
  change ⟪kernel D Γ f,f⟫_ℂ = Complex.ofReal (⟪f,kernel D Γ f⟫_ℂ).re
  rw [kernel,FourierTrace.correlation,comp_apply,adjoint_inner_left,adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem subtract :
    kernel D Γ - kernel D Δ = kernel D (diff Γ Δ) - kernel D (diff Δ Γ) := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  change ⟪(kernel D Γ - kernel D Δ) f,f⟫_ℂ =
    ⟪(kernel D (diff Γ Δ) - kernel D (diff Δ Γ)) f,f⟫_ℂ
  rw [sub_apply,sub_apply,inner_sub_left,inner_sub_left,diagonal,diagonal,diagonal,diagonal]
  have x : (diff Γ Δ).region = Γ.region \ (Γ.region ∩ Δ.region) := by
    change Γ.region \ Δ.region = _
    grind
  have y : (diff Δ Γ).region = Δ.region \ (Γ.region ∩ Δ.region) := by
    change Δ.region \ Γ.region = _
    grind
  have m := Γ.measurable.inter Δ.measurable
  rw [x,y,setIntegral_sdiff m (PhaseModulation.integrable (finite Γ) (finite D) f) inter_subset_left,
    setIntegral_sdiff m (PhaseModulation.integrable (finite Δ) (finite D) f) inter_subset_right,
    Complex.ofReal_sub,Complex.ofReal_sub]
  abel

end Continuum.Band
