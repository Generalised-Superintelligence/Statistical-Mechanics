module

public import Continuum.LogSpectrum
public import Continuum.MixedWindow
public import Continuum.FourierDuality

/-!
# Fourier duality for signed spectral tests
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
namespace Continuum.SignedDuality

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

theorem exchange {f : ℝ → ℝ} (h : Profile.{u} f) :
    Band.trace D Γ f = Band.trace Γ D f := by
  let s := data D Γ
  let t := data Γ D
  let w : s.I × t.I → ℝ := Function.uncurry (weight s t (fun x => |f x|))
  have p : 0 ≤ w := fun ⟨i,j⟩ =>
    mul_nonneg (div_nonneg (abs_nonneg _) (s.interval i).1) (sq_nonneg _)
  have z : (fun x => |f x|) 0 = 0 := by simp [h.zero]
  have g := (h.sum s.level s.interval s.powers).abs
  have q : Summable w := (summable_prod_of_nonneg p).mpr
    ⟨fun i => (rows s t (f := fun x => |f x|) z i).summable,g.congr (fun i => (rows s t (f := fun x => |f x|) z i).tsum_eq.symm)⟩
  have r : Summable (Function.uncurry (weight s t f)) := by
    apply q.of_norm_bounded
    intro ⟨i,j⟩
    simp only [w,Function.uncurry_apply_pair,weight,Real.norm_eq_abs,abs_mul,abs_div,
      abs_of_nonneg (s.interval i).1,abs_pow,abs_norm]
    exact le_rfl
  calc
    _ = ∑' i, ∑' j, weight s t f i j := tsum_congr (fun i => (rows s t h.zero i).tsum_eq.symm)
    _ = ∑' j, ∑' i, weight s t f i j := (Summable.tsum_comm (f := weight s t f) r).symm
    _ = ∑' j, ∑' i, weight t s f j i := tsum_congr fun j => tsum_congr fun i => balance s t f i j
    _ = _ := tsum_congr fun j => (rows t s h.zero j).tsum_eq

def spec : Spectrum (kernel Γ D) :=
  FermiCover.spectrum Γ.measurable Γ.bounded D.measurable D.bounded (data Γ D)

def weightOf := pair (spec D Γ)

theorem represents : Represents (kernel Γ D) (weightOf D Γ) :=
  WeightExpansion.represents (spec D Γ)

theorem effect : Effect (kernel Γ D) :=
  FourierContraction.quadratic Γ.measurable (Band.finite Γ) (Band.finite D)

theorem potential_eq {F : (Dom Γ →L[ℂ] Dom Γ) →L[ℂ] ℂ} {z : ℝ}
    (h : -1 < z) (a : Represents (kernel Γ D) F) :
    potential (z • kernel Γ D) (z • F) = Complex.ofReal (Band.trace D Γ (ell z)) := by
  refine (LogSpectrum.formula (spec D Γ) a (effect D Γ) h).trans ?_
  rw [exchange D Γ (CutTrace.logarithm h)]
  rfl

theorem union (h : Disjoint X.region Y.region) :
    kernel Γ (Band.union X Y) = kernel Γ X + kernel Γ Y := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  change ⟪kernel Γ (Band.union X Y) f,f⟫_ℂ = ⟪(kernel Γ X+kernel Γ Y) f,f⟫_ℂ
  rw [add_apply,inner_add_left,Band.diagonal,Band.diagonal,Band.diagonal,← Complex.ofReal_add,
    ← setIntegral_union h Y.measurable
      (PhaseModulation.integrable (Band.finite X) (Band.finite Γ) f)
      (PhaseModulation.integrable (Band.finite Y) (Band.finite Γ) f)]
  rfl

end Continuum.SignedDuality
