module

public import Continuum.FlatResponse
public import Continuum.AngularBand

/-!
# The unimodular factor and the exact transfer between two cuts
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
open Continuum.HardySplit (lower)
open Continuum.ExponentialLimit (field)
open Continuum.HardyLog (Data part first second)
open Continuum.DressedProjection (Solves)
namespace Continuum.FlatPhase

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

variable {ν : E} {s : ℝ}

variable {T V₀ : Full E →L[ℂ] Full E}

def spin (ν : E) (f : Full E) (x : E) :=
  Complex.exp (-((part ν f x).im : ℂ) * Complex.I)

def rotation (ν : E) (f : Full E) := op volume (spin ν f)

def amplitude (a : ℝ) := Real.exp (-a/2)

theorem measurable (ν : E) (f : Full E) : Measurable (spin ν f) :=
  Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp
    (Lp.stronglyMeasurable (part ν f)).measurable)).neg).mul measurable_const)

theorem norm (ν : E) (f : Full E) (x : E) : ‖spin ν f x‖ = 1 := by
  simp [spin,Complex.norm_exp]

theorem bounded (ν : E) (f : Full E) : Bound volume (spin ν f) 1 :=
  ⟨zero_le_one,(measurable ν f).aestronglyMeasurable,ae_of_all _ fun x => (norm ν f x).le⟩

theorem acts (ν : E) (f : Full E) : Acts (rotation ν f) (spin ν f) :=
  BoundedMultiplier.acts (bounded ν f)

theorem unitary (ν : E) (f : Full E) : Mixer.UnitaryMap (rotation ν f) :=
  Multipliers.unitary (acts ν f) (measurable ν f) (norm ν f)

theorem cancel (ν : E) (f : Full E) : adjoint (rotation ν f)*rotation ν f = 1 := by
  ext1 x
  exact (unitary ν f).1 x

theorem value (h : ν ≠ 0) (k : Data f M) :
    ∀ᵐ x ∂volume, Complex.exp (-part ν f x) = (amplitude (f x).re : ℂ) * spin ν f x := by
  filter_upwards [HardyLog.split h k] with x a
  rw [amplitude,spin,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  rw [← a,Complex.add_re,Complex.conj_re]
  apply Complex.ext <;> simp

variable {a b : ℝ}

theorem scale (h : ν ≠ 0) (k : Data f M) (m : MeasurableSet U)
    (u : ∀ᵐ x ∂volume, x ∈ U → (f x).re = a) :
    cut U * first ν f = (amplitude a : ℂ) • (rotation ν f * cut U) := by
  refine Multipliers.unique (Multipliers.congr
    (Multipliers.product (SpatialCut.acts m) (FlatResponse.factor h k)) ?_)
    (Multipliers.scale (Multipliers.product (acts ν f) (SpatialCut.acts m)) _)
  filter_upwards [value h k,u] with x e d
  by_cases j : x ∈ U
  · simp [mark,j,e,d j]
  simp [mark,j]

theorem dual (h : ν ≠ 0) (k : Data f M) (m : MeasurableSet U)
    (u : ∀ᵐ x ∂volume, x ∈ U → (f x).re = a) :
    adjoint (first ν f) * cut U = (amplitude a : ℂ) • (cut U * adjoint (rotation ν f)) := by
  have e := congrArg star (scale h k m u)
  have p : star (cut U) = cut U := SpatialCut.symmetric m
  rw [star_mul,star_smul,star_mul,p,Complex.star_def,Complex.conj_ofReal] at e
  exact e

theorem transfer (h : ν ≠ 0) (k : Data f M) (m : MeasurableSet U) (n : MeasurableSet V)
    (u : ∀ᵐ x ∂volume, x ∈ U → (f x).re = a) (v : ∀ᵐ x ∂volume, x ∈ V → (f x).re = b) (s : ℝ) :
    cut U * FlatResponse.response ν s f * cut V =
    ((amplitude a * amplitude b : ℝ) : ℂ) •
      (rotation ν f * (cut U * band (lower ν s) * cut V) * adjoint (rotation ν f)) := by
  rw [FlatResponse.response,← mul_assoc (cut U),← mul_assoc (cut U),scale h k m u,
    mul_assoc _ (adjoint (first ν f)),dual h k n v,Complex.ofReal_mul]
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,_root_.smul_apply,map_smul,smul_smul]
  rw [mul_comm]

end Continuum.FlatPhase
