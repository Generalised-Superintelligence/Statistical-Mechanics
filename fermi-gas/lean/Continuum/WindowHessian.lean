module

public import Continuum.SignedDuality
public import Continuum.SpectralHessian

/-!
# The logarithmic interaction of disjoint spatial windows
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
namespace Continuum.WindowHessian

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

def current (z u v : ℝ) : ℂ :=
  kernelPair (spec X Γ) (kernel Γ Y) (kernel Γ Z) z u v

def overlap : ℂ := weightOf X Γ (kernel Γ Y)

theorem realize {T : Dom Γ →L[ℂ] Dom Γ} (e : kernel Γ D = T) {z : ℝ} (h : -1 < z) :
    Effect T ∧ ∃ s : Spectrum T, LogSpectrum.total s z = Band.trace D Γ (ell z) := by
  subst T
  refine ⟨effect D Γ,spec D Γ,?_⟩
  rw [SignedDuality.exchange D Γ (CutTrace.logarithm h)]
  rfl

variable {D X Y Z Γ}

theorem combined_eq (a : Cuts D X Y Z) (Γ : Window E) :
    kernel Γ (combined X Y Z) = kernel Γ X+(kernel Γ Y+kernel Γ Z) := by
  unfold combined
  rw [SignedDuality.union _ _ _ (Disjoint.union_left a.xz a.yz),
    SignedDuality.union _ _ _ a.xy,add_assoc]

theorem identity (a : Cuts D X Y Z) (Γ : Window E) {z : ℝ} (h : -1 < z) :
    Complex.ofReal (mixed X Y Z Γ (ell z)) =
      -(∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (z^2:ℝ) • current X Y Z Γ z u v) := by
  obtain ⟨x,ab,e⟩ := realize _ _ (combined_eq a Γ) h
  obtain ⟨y,ac,f⟩ := realize _ _ (SignedDuality.union _ _ Γ a.xz) h
  obtain ⟨w,bc,g⟩ := realize _ _ (SignedDuality.union _ _ Γ a.yz) h
  have l := SpectralHessian.formula (spec X Γ) (spec Y Γ) (spec Z Γ) ab ac bc x y w
    (effect Z Γ) h
  rw [e,f,g] at l
  unfold mixed
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [SignedDuality.exchange Z Γ (CutTrace.logarithm h)]
  exact l

end Continuum.WindowHessian
