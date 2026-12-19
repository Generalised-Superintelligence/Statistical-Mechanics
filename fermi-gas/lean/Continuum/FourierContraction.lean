module

public import Continuum.FourierTrace

/-!
# Positivity and contractivity

Extend by zero, apply Plancherel with the angular change of variables,
then restrict to the occupied band. In particular the Gram operator
has quadratic form between zero and the identity form.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
open Continuum.FourierTrace
namespace Continuum.FourierContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}

def extend (f : Space D) := D.indicator (f : E → ℂ)

theorem square (a : MeasurableSet D) (f : Space D) : MemLp (extend f) 2 :=
  (memLp_indicator_iff_restrict a.nullMeasurableSet).mpr (Lp.memLp f)

theorem norm_eq (a : MeasurableSet D) (f : Space D) :
    (∫ x, ‖extend f x‖^2) = ‖f‖^2 := by
  rw [← HilbertRows.square,← integral_indicator a]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases j : x ∈ D <;> simp [extend,j])

theorem integrable (a : MeasurableSet D) (d : volume D < ⊤) (f : Space D) :
    Integrable (extend f) := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr d.ne
  exact (integrable_indicator_iff a).mpr ((Lp.memLp f).integrable (by norm_num))

theorem parseval (a : MeasurableSet D) (d : volume D < ⊤) (f : Space D) :
    (∫ p, ‖𝓕 (extend f) p‖^2) = ‖f‖^2 := by
  let g := (square a f).toLp _
  have e : (∫ p, ‖𝓕 (extend f) p‖^2) = ‖𝓕 g‖^2 := by
    rw [← HilbertRows.square]
    apply integral_congr_ae
    filter_upwards [Plancherel.identify (integrable a d f) (square a f)] with p v
    exact congrArg (fun z : ℂ => ‖z‖^2) v.symm
  rw [e,Lp.norm_fourier_eq,← HilbertRows.square,← norm_eq a]
  apply integral_congr_ae
  filter_upwards [(square a f).coeFn_toLp] with x v
  rw [show g x = extend f x from v]

theorem identity (a : MeasurableSet D) (f : Space D) (p : E) :
    pair (volume.restrict D) wave f p =
      (↑(Real.sqrt (unitMass E)):ℂ) * 𝓕 (extend f) ((2*π)⁻¹ • p) := by
  rw [pair,← integral_indicator a,Real.fourier_eq',← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases v : x ∈ D
  · simp only [extend,indicator_of_mem v,wave,phase,real_inner_smul_right,smul_eq_mul,mul_assoc]
    rw [real_inner_comm x p,show -2*(π*((2*π)⁻¹ * ⟪x,p⟫_ℝ)) = -⟪x,p⟫_ℝ by field_simp]
  · simp [extend,v]

theorem full_energy (a : MeasurableSet D) (d : volume D < ⊤) (f : Space D) :
    (∫ p, ‖pair (volume.restrict D) wave f p‖^2) = ‖f‖^2 := by
  have j : 0 ≤ unitMass E := by unfold unitMass; positivity
  simp only [identity a,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt j]
  have t := volume.integral_comp_smul_of_nonneg
    (fun x => ‖𝓕 (extend f) x‖^2) (2*π)⁻¹ (hR := by positivity)
  rw [integral_const_mul,t,parseval a d f,smul_eq_mul]
  unfold unitMass
  simp only [inv_inv,inv_pow]
  field_simp

theorem contraction (a : MeasurableSet D) (d : volume D < ⊤) (g : volume Γ < ⊤)
    (f : Space D) : ‖transform d g f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← HilbertRows.square,← full_energy a d f]
  refine (integral_congr_ae ?_).le.trans (setIntegral_le_integral
    (f := fun p => ‖pair (volume.restrict D) wave f p‖^2) ?_ (ae_of_all _ fun _ => sq_nonneg _))
  · filter_upwards [integral_form d g f] with p v
    rw [v,pair]
  · have m := Plancherel.square (integrable a d f) (square a f)
    have i := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
    simp only [identity a,norm_mul,mul_pow]
    exact (i.comp_smul (by positivity : (2*π)⁻¹ ≠ 0)).const_mul _

theorem quadratic (a : MeasurableSet D) (d : volume D < ⊤) (g : volume Γ < ⊤)
    (f : Space D) : (⟪f, FourierTrace.correlation d g f⟫_ℂ).re ∈ Icc 0 (‖f‖^2) := by
  rw [FourierTrace.correlation,comp_apply,adjoint_inner_right]
  change RCLike.re (⟪transform d g f,transform d g f⟫_ℂ) ∈ _
  rw [inner_self_eq_norm_sq]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (contraction a d g f) 2⟩

end Continuum.FourierContraction
