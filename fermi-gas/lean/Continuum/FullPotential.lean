module

public import Continuum.WindowLog

/-!
# Matching the potential before and after restriction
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
open Continuum.Rates (Scale Poly Rapid)
open Continuum.SmoothFamily (Movable)
open Continuum.MultiplierFamily (Spatial)
open Continuum.RegularPacket (Regular)
open Continuum.HardySplit (lower)
open Continuum.HardyLog (Data part first)
open Continuum.LipFamily (LipschitzOn)
open Continuum.FlatPhase (spin rotation)
open Continuum.FlatResponse (response)
open Continuum.PacketModel (Models Preserves)
open Continuum.DressedProjection (Solves left right)
open Continuum.Band (Window Dom)
open Continuum.PlaneRows (plane fourier projection)
open Continuum.ZeroExtension (pad)
open Continuum.CountKernel (unitMass)
open Continuum.SpatialMask (mask)
open Continuum.AngularBand (occupied)
open Continuum.PacketFrame (frame compress)
open Continuum.SquareFTC (unit)
open Continuum.RealResolvent (price)
open Continuum.WaveComparison (factor primary secondary)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WaveMask (pencil potential)
open Continuum.WaveResponse (deformed forward)
open Continuum.FlatPhase (amplitude)
open Continuum.SeparableResponse (attenuation)
open Continuum.SignedDuality (spec)
open Continuum.TraceDefect (Cross)
open Continuum.WindowVariation (Variation vector)
open Continuum.WavePrice (logWeight)
open Continuum.WindowLog (label logarithm)
namespace Continuum.FullPotential

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {z u v : ℝ}

variable (X Y Z z u v)

def operator : Full E →L[ℂ] Full E :=
  (↑(u*z):ℂ) • cut X.region + ((↑(v*z):ℂ) • cut Y.region + (↑(1*z):ℂ) • cut Z.region)

variable {X Y Z z u v}

theorem commute (D X Y Z : Window E) (z u v : ℝ) (a : E) (f : Full E) :
    potential D X Y Z z u v (frame D a f) = frame D a (operator X Y Z z u v f) := by
  simp only [potential,operator,_root_.smul_apply,add_apply,PacketFrame.label,map_add,map_smul_of_tower,
    Complex.coe_smul,one_mul]
  rw [smul_add,smul_add,smul_smul,smul_smul,mul_comm z u,mul_comm z v]

theorem acts (a : Cuts D X Y Z) (z u v : ℝ) :
    Acts (operator X Y Z z u v) (fun x => (↑(label X Y Z u v x*z) : ℂ)) := by
  refine Multipliers.congr (Multipliers.add
    (Multipliers.scale (SpatialCut.acts X.measurable) (↑(u*z):ℂ))
    (Multipliers.add (Multipliers.scale (SpatialCut.acts Y.measurable) (↑(v*z):ℂ))
      (Multipliers.scale (SpatialCut.acts Z.measurable) (↑(1*z):ℂ)))) ?_
  exact ae_of_all _ fun x => WindowLog.rule a u v (j := fun w => w*z) (zero_mul z) x

theorem self_adjoint (a : Cuts D X Y Z) (z u v : ℝ) :
    adjoint (operator X Y Z z u v) = operator X Y Z z u v := by
  apply Multipliers.duality (acts a z u v)
  exact Multipliers.congr (acts a z u v) (ae_of_all _ fun _ => (Complex.conj_ofReal _).symm)

theorem cutoff (a : Cuts D X Y Z) (z u v : ℝ) :
    cut D.region * operator X Y Z z u v = operator X Y Z z u v := by
  refine Multipliers.unique (Multipliers.congr
    (Multipliers.product (SpatialCut.acts D.measurable) (acts a z u v)) ?_) (acts a z u v)
  refine ae_of_all _ fun x => ?_
  by_cases h : x ∈ D.region
  · simp [mark,h]
  have l : x ∉ X.region := fun t => h (a.inside (Or.inl (Or.inl t)))
  have r : x ∉ Y.region := fun t => h (a.inside (Or.inl (Or.inr t)))
  have t : x ∉ Z.region := fun t => h (a.inside (Or.inr t))
  simp [label,l,r,t]

theorem exponential (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit) :
    Acts (1+operator X Y Z z u v) (ExponentialLimit.field (logarithm X Y Z z u v)) := by
  refine Multipliers.congr (Multipliers.add Multipliers.one (acts a z u v)) ?_
  filter_upwards [WindowLog.evaluate a z u v] with x e
  rw [Pi.add_apply,Pi.one_apply,ExponentialLimit.field,e,← Complex.ofReal_exp,
    logWeight,Real.exp_log (SeparableResponse.positive h (WindowLog.allowed _ _ _ b c x)),
    Complex.ofReal_add,Complex.ofReal_one]

theorem bound (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit) :
    ‖operator X Y Z z u v‖ ≤ price z := by
  refine Multipliers.bound (acts a z u v) (WavePrice.positive h).le (ae_of_all _ fun x => ?_)
  have d := WindowLog.allowed X Y Z b c x
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg d.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) d.2).trans (WavePrice.parameter h)

end Continuum.FullPotential
