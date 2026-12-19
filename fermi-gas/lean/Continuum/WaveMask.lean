module

public import Continuum.PlaneRows
public import Continuum.CompressionAlgebra

/-!
# Spectral compression of a spatial mask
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
namespace Continuum.WaveMask

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

theorem restrict (i : X.region ⊆ D.region) :
    adjoint (SpatialMask.includeMap D X) ∘L fourier D Γ = fourier X Γ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  rw [comp_apply]
  filter_upwards [SpatialMask.back D X i (fourier D Γ f),
    ae_restrict_of_ae_restrict_of_subset i
      (FourierTrace.integral_form (Band.finite Γ) (Band.finite D) f),
    FourierTrace.integral_form (Band.finite Γ) (Band.finite X) f] with p a b c
  exact a.trans (b.trans c.symm)

theorem compress (i : X.region ⊆ D.region) :
    pull (fourier D Γ) (mask D X) = kernel Γ X := by
  exact CompressionAlgebra.transport (restrict D X Γ i) (SpatialMask.projection D X i)

theorem square : mask D X * mask D X = mask D X := by
  have h := MarkedWindows.constant D X (SpatialMask.acts D X)
    (z := 1) (fun p hp => by simp [mark,hp])
  rw [one_smul] at h
  exact h

theorem separate {T : Dom D →L[ℂ] Dom D} {f : E → ℂ} (h : Acts T f)
    (p : ∀ x ∈ X.region, f x = 1) (q : ∀ x ∈ Y.region, f x = 0) :
    Separates T (mask D X) (mask D Y) := by
  have a := MarkedWindows.constant D X h p
  have b := MarkedWindows.constant D Y h q
  rw [one_smul] at a
  have z : (0:ℂ) • mask D Y = 0 := by ext x; simp
  rw [z] at b
  exact ⟨a,(MarkedWindows.commute D X h).symm.trans a,
    b,(MarkedWindows.commute D Y h).symm.trans b⟩

def potential (z u v : ℝ) := z • (u • mask D X + (v • mask D Y + mask D Z))

def pencil (z u v : ℝ) := z • (u • kernel Γ X + (v • kernel Γ Y + kernel Γ Z))

theorem commutes {T : Dom D →L[ℂ] Dom D} {f : E → ℂ} (h : Acts T f) (z u v : ℝ) :
    T * potential D X Y Z z u v = potential D X Y Z z u v * T := by
  have e (W : Window E) : T * mask D W = mask D W * T := MarkedWindows.commute _ _ h
  exact CompressionAlgebra.commutation (e X) (e Y) (e Z) z u v

variable {D X Y Z}

theorem all (a : Cuts D X Y Z) (z u v : ℝ) :
    pull (fourier D Γ) (potential D X Y Z z u v) = pencil X Y Z Γ z u v := by
  have x : X.region ⊆ D.region := fun _ h => a.inside (Or.inl (Or.inl h))
  have y : Y.region ⊆ D.region := fun _ h => a.inside (Or.inl (Or.inr h))
  have w : Z.region ⊆ D.region := fun _ h => a.inside (Or.inr h)
  have p := CompressionAlgebra.weights (fourier D Γ) (mask D X) (mask D Y) (mask D Z) z u v
  rw [compress _ _ _ x,compress _ _ _ y,compress _ _ _ w] at p
  exact p

theorem invertible (a : Cuts D X Y Z) {z u v : ℝ} (h : -1 < z) (b : u ∈ SquareFTC.unit)
    (c : v ∈ SquareFTC.unit) : IsUnit (1+pencil X Y Z Γ z u v) := by
  have e := SignedDuality.effect (MixedWindow.combined X Y Z) Γ
  rw [WindowHessian.combined_eq a Γ] at e
  exact PencilBound.invertible (PencilBound.triple (spec X Γ) (spec Y Γ) (spec Z Γ)
    (fun x => (e x).2) b c) h

end Continuum.WaveMask
