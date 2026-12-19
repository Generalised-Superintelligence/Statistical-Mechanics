module

public import Continuum.IntervalHalf
public import Continuum.ZeroExtension

/-!
# The full-line inverse Fourier transform of finite time truncations

The angular normalization agrees with the compression used in Band.
The finite-time inverse transform is represented on the whole line.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap FourierTransform
open scoped ComplexConjugate InnerProductSpace Classical FourierTransform ENNReal
open Continuum.Band (Window Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalShells (segment)
open Continuum.PhaseModulation (value)
open Continuum.FourierRows (wave phase)
open Continuum.FourierTrace (transform)
namespace Continuum.OffBandProjection

abbrev Full := Lp ℂ 2 (volume : Measure ℝ)

def amplitude : ℝ := Real.sqrt (CountKernel.unitMass ℝ)

theorem amp_square : amplitude ^ 2 = (2*Real.pi)⁻¹ := by
  unfold amplitude CountKernel.unitMass
  rw [Module.finrank_self,pow_one,Real.sq_sqrt (by positivity)]

theorem wave_symm (x y : ℝ) : wave x y = wave y x := by
  rw [wave,wave,phase,phase,real_inner_comm]

def backward (u : ℝ → ℂ) (x : ℝ) :=
  (amplitude:ℂ) * 𝓕 u ((-(2*Real.pi))⁻¹ • x)

theorem backward_mem {u : ℝ → ℂ} (h : Integrable u) (p : MemLp u 2) :
    MemLp (backward u) 2 := by
  have a := Plancherel.square h p
  have b := (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a
  have k : Continuous (fun x : ℝ => (-(2*Real.pi))⁻¹ • x) := by fun_prop
  have c : Continuous (backward u) :=
    continuous_const.mul ((Plancherel.continuous h).comp k)
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  simp only [backward,norm_mul,mul_pow]
  exact (b.comp_smul
    (show (-(2*Real.pi))⁻¹ ≠ 0 from inv_ne_zero (neg_ne_zero.mpr (by positivity)))).const_mul _

theorem backward_integral (u : ℝ → ℂ) (x : ℝ) :
    backward u x = ∫ t, conj (wave x t) * u t := by
  rw [backward,Real.fourier_eq',← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [wave,phase,amplitude,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.conj_I,real_inner_smul_right,real_inner_comm x t]
  simp only [smul_eq_mul,mul_assoc]
  rw [show -2 * (Real.pi * ((-(2*Real.pi))⁻¹ * ⟪x,t⟫_ℝ)) = ⟪x,t⟫_ℝ by
        field_simp,
    Complex.ofReal_neg,neg_mul_neg]

theorem backward_pair {u v : ℝ → ℂ} (hu : Integrable u) (hmu : MemLp u 2)
    (hv : Integrable v) (hmv : MemLp v 2) :
    (∫ x, conj (backward u x) * backward v x) = ∫ y, conj (u y) * v y := by
  let h (x : ℝ) := conj (𝓕 u x) * 𝓕 v x
  have e (x : ℝ) :
      conj (backward u x) * backward v x =
        ((amplitude ^ 2 : ℝ):ℂ) * h ((-(2*Real.pi))⁻¹ • x) := by
    simp only [backward,map_mul,Complex.conj_ofReal,Complex.ofReal_pow,h]
    ring
  simp_rw [e]
  rw [integral_const_mul,volume.integral_comp_inv_smul h (-(2*Real.pi))]
  simp only [Module.finrank_self,pow_one,abs_neg,abs_of_pos (show 0 < 2*Real.pi by positivity),
    Complex.real_smul,amp_square,Complex.ofReal_inv,← mul_assoc]
  have neq : ((2*Real.pi:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show (2*Real.pi:ℝ) ≠ 0 by positivity)
  rw [inv_mul_cancel₀ neq,one_mul]
  exact Plancherel.product hu hmu hv hmv

def temporal (Γ : Window ℝ) (s : ℝ) : Dom Γ →L[ℂ] Dom (segment 0 s) :=
  transform (Band.finite Γ) (Band.finite (segment 0 s))

def truncated (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) :=
  (segment 0 s).region.indicator (value f)

theorem pad_eq (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) :
    ZeroExtension.pad volume (segment 0 s).region (temporal Γ s f) =ᵐ[volume]
      truncated Γ s f := by
  refine (ZeroExtension.extension (segment 0 s).measurable _).trans ?_
  exact (ae_eq_restrict_iff_indicator_ae_eq (segment 0 s).measurable).mp
    (FourierTrace.integral_form (Band.finite Γ) (Band.finite (segment 0 s)) f)

theorem trunc_mem (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) :
    MemLp (truncated Γ s f) 2 :=
  (Lp.memLp _).ae_eq (pad_eq Γ s f)

theorem trunc_integrable (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) :
    Integrable (truncated Γ s f) := by
  apply (integrable_indicator_iff (segment 0 s).measurable).mpr
  let _ : IsFiniteMeasure (volume.restrict (segment 0 s).region) :=
    isFiniteMeasure_restrict.mpr (Band.finite (segment 0 s)).ne
  exact ((Lp.memLp (temporal Γ s f)).integrable (by norm_num)).congr
    (FourierTrace.integral_form (Band.finite Γ) (Band.finite (segment 0 s)) f)

def lifted (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) : Full :=
  (backward_mem (trunc_integrable Γ s f) (trunc_mem Γ s f)).toLp _

theorem lifted_ae (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) :
    lifted Γ s f =ᵐ[volume] backward (truncated Γ s f) :=
  (backward_mem (trunc_integrable Γ s f) (trunc_mem Γ s f)).coeFn_toLp

theorem lifted_integral (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) (x : ℝ) :
    backward (truncated Γ s f) x = ∫ t in (segment 0 s).region, conj (wave x t) * value f t := by
  rw [backward_integral,← integral_indicator (segment 0 s).measurable]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases h : t ∈ (segment 0 s).region <;> simp [truncated,h]

theorem lifted_pair (Γ : Window ℝ) (s t : ℝ) (f g : Dom Γ) :
    ⟪lifted Γ s f,lifted Γ t g⟫_ℂ =
      ∫ x, conj (truncated Γ s f x) * truncated Γ t g x := by
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans
    (backward_pair (trunc_integrable Γ s f) (trunc_mem Γ s f)
      (trunc_integrable Γ t g) (trunc_mem Γ t g))
  filter_upwards [lifted_ae Γ s f,lifted_ae Γ t g] with x a b
  simp only [a,b,RCLike.inner_apply,starRingEnd_apply,mul_comm]

theorem lifted_band (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) :
    ZeroExtension.restrict volume Γ.region (lifted Γ s f) = kernel Γ (segment 0 s) f := by
  let μ := volume.restrict Γ.region
  let ν := volume.restrict (segment 0 s).region
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (Band.finite Γ).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (Band.finite (segment 0 s)).ne
  have e : kernel Γ (segment 0 s) f =ᵐ[μ] fun x =>
      ∫ t, conj (wave t x) * temporal Γ s f t ∂ν := by
    change adjoint (temporal Γ s) (temporal Γ s f) =ᵐ[μ] _
    unfold temporal FourierTrace.transform
    rw [KernelProduct.adjoint_eq]
    exact FiniteKernel.apply_ae _ _ (KernelProduct.reverse FourierRows.bounded) _
  apply Lp.ext
  filter_upwards [ZeroExtension.action Γ.region (lifted Γ s f),
    ae_restrict_of_ae (lifted_ae Γ s f),e] with x a b c
  rw [a,b,c,lifted_integral]
  apply integral_congr_ae
  filter_upwards [FourierTrace.integral_form (Band.finite Γ) (Band.finite (segment 0 s)) f] with t h
  rw [wave_symm x t,show temporal Γ s f t = value f t from h]

theorem same_time_pair (Γ : Window ℝ) (s : ℝ) (f g : Dom Γ) :
    ⟪lifted Γ s f,lifted Γ s g⟫_ℂ = ⟪f,kernel Γ (segment 0 s) g⟫_ℂ := by
  let P := ZeroExtension.pad volume (segment 0 s).region
  calc
    _ = ∫ x, conj (truncated Γ s f x) * truncated Γ s g x := lifted_pair Γ s s f g
    _ = ⟪P (temporal Γ s f), P (temporal Γ s g)⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [pad_eq Γ s f,pad_eq Γ s g] with x a b
      change _ = ⟪P (temporal Γ s f) x,P (temporal Γ s g) x⟫_ℂ
      rw [show P (temporal Γ s f) x = truncated Γ s f x from a,
        show P (temporal Γ s g) x = truncated Γ s g x from b,RCLike.inner_apply,mul_comm]
    _ = ⟪temporal Γ s f,temporal Γ s g⟫_ℂ :=
      ZeroExtension.inner (segment 0 s).measurable _ _
    _ = _ := by
      change _ = ⟪f,adjoint (temporal Γ s) (temporal Γ s g)⟫_ℂ
      rw [adjoint_inner_right]

theorem nested_pair (Γ : Window ℝ) {s t : ℝ} (st : s ≤ t) (f : Dom Γ) :
    ⟪lifted Γ t f,lifted Γ s f⟫_ℂ =
      ((∫ x in (segment 0 s).region, ‖value f x‖^2):ℝ) := by
  rw [lifted_pair,← integral_complex_ofReal (μ := volume.restrict (segment 0 s).region)
    (f := fun x => ‖value f x‖^2),← integral_indicator (segment 0 s).measurable]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases h : x ∈ (segment 0 s).region
  · have ht : x ∈ (segment 0 t).region := by
      change x ∈ Ico 0 s at h
      change x ∈ Ico 0 t
      exact ⟨h.1,h.2.trans_le st⟩
    simp only [truncated,indicator_of_mem h,indicator_of_mem ht]
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · simp [truncated,h]

end Continuum.OffBandProjection
