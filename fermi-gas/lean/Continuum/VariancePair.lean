module

public import Continuum.LogSpectrum
public import Continuum.VarianceResolvent

/-!
# The second spectral polynomial and its mixed term
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.VarianceResolvent (variance)
namespace Continuum.VariancePair

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {F G : (H →L[ℂ] H) →L[ℂ] ℂ}

variable {C : H →L[ℂ] H} {J : (H →L[ℂ] H) →L[ℂ] ℂ}

omit [CompleteSpace H] in
theorem formula (s : Spectrum A) :
    Complex.ofReal (∑' i, variance (s.level i)) = pair s (1-A) := by
  rw [Complex.ofReal_tsum]
  refine (HasSum.tsum_eq ((TraceWeight.value s (1-A)).congr_fun ?_))
  intro i
  have h : (1 : H →L[ℂ] H) (s.basis i) = s.basis i := rfl
  rw [sub_apply,h,s.eigen,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    s.basis.orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one,variance,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

theorem cross (a : Represents A F) (b : Represents B G) : F B = G A := by
  simpa only [one_mul,mul_one] using TraceWeight.cyclic a b 1 1

theorem mixed (a : Represents A F) (b : Represents B G)
    (C : H →L[ℂ] H) (J : (H →L[ℂ] H) →L[ℂ] ℂ) :
    (F+(G+J)) (1-(A+(B+C))) + J (1-C) -
      ((F+J) (1-(A+C)) + (G+J) (1-(B+C))) = -(2*F B) := by
  simp only [add_apply,map_sub,map_add,cross a b]
  ring

end Continuum.VariancePair
