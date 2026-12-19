module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Fourier integral of a function in L¹ and L²

Identify the continuous integral representative with the Hilbert
space Fourier transform by testing both against smooth functions of
compact support. The phase convention is exp(−2πi⟨x,ξ⟩).
-/

@[expose] public section
noncomputable section
open Real MeasureTheory SchwartzMap FourierTransform
open scoped ContDiff FourierTransform RealInnerProductSpace ComplexConjugate
namespace Continuum.Plancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {f g : E → ℂ}

theorem continuous (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ E) continuous_fourierChar
    continuous_inner h

theorem dual (h : Integrable f) (u : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ E) continuous_fourierChar continuous_inner h u

theorem test (h : Integrable f) (u : MemLp f 2) (g : 𝓢(E,ℂ)) :
    (∫ ξ, g ξ • (𝓕 (u.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ) = ∫ ξ, g ξ • 𝓕 f ξ := by
  rw [← Lp.toTemperedDistribution_apply,← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul]
  rw [← dual g.integrable h]
  apply integral_congr_ae
  filter_upwards [u.coeFn_toLp] with x p
  rw [p]
  rfl

theorem identify (h : Integrable f) (u : MemLp f 2) :
    ⇑((𝓕 (u.toLp f) : Lp ℂ 2 (volume : Measure E))) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (u.toLp f) : Lp ℂ 2 (volume : Measure E))).locallyIntegrable (by norm_num)) (continuous h).locallyIntegrable
  intro g s k
  have a : HasCompactSupport (Complex.ofRealCLM ∘ g) := k.comp_left rfl
  have b : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using test h u (a.toSchwartzMap b)

theorem square (h : Integrable f) (u : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (Lp.memLp (𝓕 (u.toLp f) : Lp ℂ 2 (volume : Measure E))).ae_eq (identify h u)

theorem product (h : Integrable f) (u : MemLp f 2) (k : Integrable g) (v : MemLp g 2) :
    (∫ ξ, conj (𝓕 f ξ) * 𝓕 g ξ) = ∫ x, conj (f x) * g x := by
  have l := Lp.inner_fourier_eq (u.toLp f) (v.toLp g)
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def] at l
  refine Eq.trans ?_ (l.trans ?_)
  · apply integral_congr_ae
    filter_upwards [identify h u,identify k v] with x a b
    rw [a,b,RCLike.inner_apply,mul_comm]
  · apply integral_congr_ae
    filter_upwards [u.coeFn_toLp,v.coeFn_toLp] with x a b
    rw [a,b,RCLike.inner_apply,mul_comm]

theorem translate (f : E → ℂ) (v x : E) :
    𝓕 (fun y => f (y+v)) x = Complex.exp ((2*π*⟪v,x⟫:ℝ) * Complex.I) * 𝓕 f x := by
  have k := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ E) f v) x
  simpa only [Function.comp_def,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul] using! k

end Continuum.Plancherel
