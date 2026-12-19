module

public import Continuum.WindowHessian
public import Continuum.VariancePair

/-!
# The mixed number variance is independent of the background window
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res affine line regular cont)
open Continuum.LogPotential (potential gradient)
open Continuum.PencilBound (Effect lower)
open Continuum.LogResolvent (ell)
open Continuum.Band (Window Dom kernel data)
open Continuum.FourierDuality (weight rows balance)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec effect weightOf)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.SpectralHessian (kernelPair)
open Continuum.VarianceResolvent (variance)
open Continuum.WindowHessian (overlap current)
namespace Continuum.WindowVariance

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

theorem evaluation {A : Dom Γ →L[ℂ] Dom Γ} (e : kernel Γ D = A)
    {F : (Dom Γ →L[ℂ] Dom Γ) →L[ℂ] ℂ} (a : Represents A F) :
    Complex.ofReal (Band.trace D Γ variance) = F (1-A) := by
  subst A
  rw [SignedDuality.exchange D Γ CutTrace.fluctuation,
    TraceWeight.unique a (SignedDuality.represents D Γ)]
  exact VariancePair.formula (spec D Γ)

variable {D X Y Z Γ}

theorem identity (a : Cuts D X Y Z) (Γ : Window E) :
    Complex.ofReal (mixed X Y Z Γ variance) = -(2 * overlap X Y Γ) := by
  have i : Represents (kernel Γ X) (weightOf X Γ) := SignedDuality.represents X Γ
  have j : Represents (kernel Γ Y) (weightOf Y Γ) := SignedDuality.represents Y Γ
  have k : Represents (kernel Γ Z) (weightOf Z Γ) := SignedDuality.represents Z Γ
  simp only [mixed,Pi.add_apply,Pi.sub_apply,Complex.ofReal_sub,Complex.ofReal_add]
  rw [evaluation _ _ (WindowHessian.combined_eq a Γ) (TraceWeight.add i (TraceWeight.add j k)),
    evaluation Z Γ rfl k,evaluation _ _ (SignedDuality.union _ _ Γ a.xz) (TraceWeight.add i k),
    evaluation _ _ (SignedDuality.union _ _ Γ a.yz) (TraceWeight.add j k)]
  exact VariancePair.mixed i j _ _

theorem independence {W : Window E} (a : Cuts D X Y Z) (b : Cuts D X Y W) (Γ : Window E) :
    mixed X Y Z Γ variance = mixed X Y W Γ variance :=
  Complex.ofReal_inj.mp ((identity a Γ).trans (identity b Γ).symm)

end Continuum.WindowVariance
