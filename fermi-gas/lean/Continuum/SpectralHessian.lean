module

public import Continuum.MixedHessian
public import Continuum.LogSpectrum

/-!
# A two-parameter identity for mixed spectral logarithms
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
namespace Continuum.SpectralHessian

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {C : H →L[ℂ] H} {z : ℝ}

def kernelPair (s : Spectrum A) (B C : H →L[ℂ] H) (z u v : ℝ) : ℂ :=
  let R := res (z • (u • A + (v • B + C)))
  pair s (R * B * R)

omit [CompleteSpace H] in
theorem simplify (s : Spectrum A) (B C : H →L[ℂ] H) (z u v : ℝ) :
    MixedHessian.response (z • pair s) (z • A) (z • B) (z • C) u v =
      (z^2:ℝ) • kernelPair s B C z u v := by
  unfold MixedHessian.response kernelPair
  dsimp only
  rw [smul_add z,smul_add z,smul_comm z u,smul_comm z v,smul_apply,
    mul_smul_comm,smul_mul_assoc,map_smul_of_tower,pow_two,mul_smul]

theorem formula (a : Spectrum A) (b : Spectrum B) (c : Spectrum C)
    (ab : Spectrum (A+(B+C))) (ac : Spectrum (A+C)) (bc : Spectrum (B+C))
    (p : Effect (A+(B+C))) (q : Effect (A+C)) (r : Effect (B+C)) (w : Effect C)
    (h : -1 < z) :
    Complex.ofReal (LogSpectrum.total ab z + LogSpectrum.total c z -
      (LogSpectrum.total ac z + LogSpectrum.total bc z)) =
      -(∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (z^2 : ℝ) • kernelPair a B C z u v) := by
  have i : Represents A (pair a) := WeightExpansion.represents a
  have j : Represents B (pair b) := WeightExpansion.represents b
  have k : Represents C (pair c) := WeightExpansion.represents c
  have g := MixedHessian.difference (TraceWeight.smul i z) (TraceWeight.smul j z)
    (TraceWeight.smul k z) (PencilBound.cube a b c (fun x => (p x).2) h)
  simp only [simplify] at g
  refine Eq.trans ?_ g
  rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
    ← LogSpectrum.formula ab (TraceWeight.add i (TraceWeight.add j k)) p h,
    ← LogSpectrum.formula ac (TraceWeight.add i k) q h,
    ← LogSpectrum.formula bc (TraceWeight.add j k) r h,← LogSpectrum.formula c k w h]
  simp only [smul_add]
  abel

end Continuum.SpectralHessian
