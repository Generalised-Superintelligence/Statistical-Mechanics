module

public import Continuum.OffBandProjectionFourier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The oscillating endpoint of the finite-time transform
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap FourierTransform
open scoped ComplexConjugate InnerProductSpace Classical FourierTransform Real
open Continuum.Band (Window Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalShells (segment)
open Continuum.PhaseModulation (value)
open Continuum.FourierRows (phase wave)
namespace Continuum.OffBandProjection

def finiteKernel (s x p : ℝ) :=
  KernelProduct.product (volume.restrict (segment 0 s).region) wave x p

theorem lifted_kernel (Γ : Window ℝ) (s : ℝ) (f : Dom Γ) (x : ℝ) :
    backward (truncated Γ s f) x = ∫ p in Γ.region, finiteKernel s x p * f p := by
  let μ := volume.restrict Γ.region
  let ν := volume.restrict (segment 0 s).region
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (Band.finite Γ).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (Band.finite (segment 0 s)).ne
  have a : Integrable (fun p => f p) μ := (Lp.memLp f).integrable (by norm_num)
  have b : Integrable (fun _ : ℝ => (1:ℂ)) ν := integrable_const _
  have c : Measurable (fun z : ℝ × ℝ => conj (wave x z.1) * wave z.1 z.2) := by
    unfold wave phase
    fun_prop
  have m : Integrable (fun z : ℝ × ℝ => conj (wave x z.1) * wave z.1 z.2 * f z.2) (ν.prod μ) := by
    have h := (b.mul_prod a).bdd_mul c.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [norm_mul,RCLike.norm_conj,FourierRows.amplitude,FourierRows.amplitude])
    simpa only [Function.uncurry_apply_pair,one_mul] using h
  rw [lifted_integral]
  calc
    _ = ∫ t, ∫ p, conj (wave x t) * wave t p * f p ∂μ ∂ν := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      change conj (wave x t) * (∫ p, wave t p * f p ∂μ) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun p => by ring
    _ = ∫ p, ∫ t, conj (wave x t) * wave t p * f p ∂ν ∂μ :=
      integral_integral_swap m
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      change _ = (∫ t, conj (wave t x) * wave t p ∂ν) * f p
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change conj (wave x t) * wave t p * f p = conj (wave t x) * wave t p * f p
        rw [wave_symm x t]

def factor (s x p : ℝ) :=
  (Complex.I / (2 * (Real.pi:ℂ))) *
    (1 - Complex.exp (↑(s * (x-p)) * Complex.I)) / ↑(x-p)

theorem eval_kernel {s x p : ℝ} (hs : 0 ≤ s) (hne : x ≠ p) :
    finiteKernel s x p = factor s x p := by
  have hd : (↑(x-p):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hc : (↑(x-p):ℂ) * Complex.I ≠ 0 := mul_ne_zero hd Complex.I_ne_zero
  have hn : (2 * (Real.pi:ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold finiteKernel KernelProduct.product
  simp_rw [FourierRows.correlation]
  rw [integral_const_mul]
  change (CountKernel.unitMass ℝ : ℂ) *
      (∫ t in Ico 0 s, phase t (p-x)) = _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hphase (t : ℝ) : phase t (p-x) =
      Complex.exp (((↑(x-p):ℂ) * Complex.I) * ↑t) := by
    unfold phase
    rw [Real.inner_apply]
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  rw [integral_exp_mul_complex hc]
  unfold CountKernel.unitMass factor
  simp only [Module.finrank_self, pow_one, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show ((↑(x-p):ℂ) * Complex.I) * ↑s = ↑(s*(x-p)) * Complex.I by push_cast; ring]
  field_simp [Complex.I_ne_zero, hd, hn, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  congr 1
  ring

end Continuum.OffBandProjection
