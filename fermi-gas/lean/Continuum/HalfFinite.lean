module

public import Continuum.HalfPhase
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier matrix elements of a finite interval

The Gram row representation gives a double integral on the band.
Its scalar kernel can be evaluated off the null diagonal. Both the
integral and its integrability hold for all Hilbert-space vectors.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace RealInnerProductSpace
open Continuum.RoundWindow (reference)
open Continuum.Band (Dom)
open Continuum.IntervalShells (segment)
open Continuum.FourierRows (wave)
open Continuum.HalfPhase (μ square)
namespace Continuum.HalfFinite

local notation "Γ" => (reference ℝ)
abbrev ν (s : ℝ) := volume.restrict ((segment 0 s).region)

local instance : IsFiniteMeasure μ := HalfPhase.finite
local instance (s : ℝ) : IsFiniteMeasure (ν s) :=
  isFiniteMeasure_restrict.mpr (Band.finite (segment 0 s)).ne

def factor (s p q : ℝ) :=
  (Complex.I / (2 * (Real.pi:ℂ))) *
    (1 - Complex.exp (↑(s * (p-q)) * Complex.I)) / ↑(p-q)

private def actual (s p q : ℝ) : ℂ :=
  KernelProduct.product (ν s) wave p q

private lemma actual_integrable (s : ℝ) (f g : Dom Γ) :
    Integrable (fun pq : ℝ × ℝ => actual s pq.1 pq.2 *
      (conj (f pq.1) * g pq.2)) square := by
  have a : Integrable (fun p => conj (f p)) μ := by
    apply ((Lp.memLp f).integrable (by norm_num)).norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    exact ae_of_all _ fun _ => (RCLike.norm_conj _).le
  have b : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have h := KernelTrace.product_bound (ν s) (FourierRows.bounded (E := ℝ))
  exact (a.mul_prod b).bdd_mul h.measurable.aestronglyMeasurable
    (ae_of_all _ fun _ => h.bound ..)

private lemma actual_form (s : ℝ) (f g : Dom Γ) :
    ⟪f,Band.kernel Γ (segment 0 s) g⟫_ℂ =
      ∫ pq : ℝ × ℝ, actual s pq.1 pq.2 * (conj (f pq.1) * g pq.2) ∂square := by
  let h := FourierRows.bounded (E := ℝ)
  change ⟪f,KernelProduct.compression μ (ν s) h g⟫_ℂ = _
  rw [L2.inner_def, integral_prod _ (actual_integrable s f g)]
  apply integral_congr_ae
  filter_upwards [KernelProduct.rows μ (ν s) h g] with p hp
  rw [RCLike.inner_apply, hp, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [KernelProduct.representative μ (ν s) h p] with q hq
  rw [RCLike.inner_apply, hq, starRingEnd_self_apply]
  unfold actual
  ring

private lemma off_diagonal : ∀ᵐ pq : ℝ × ℝ ∂square, pq.1 ≠ pq.2 := by
  rw [ae_iff]
  simp only [not_not]
  change μ.prod μ {pq : ℝ × ℝ | pq.1 = pq.2} = 0
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (p : ℝ) : Prod.mk p ⁻¹' {pq : ℝ × ℝ | pq.1 = pq.2} = {p} := by
    ext q
    simp [eq_comm]
  simp [h]

private lemma eval_actual {s p q : ℝ} (hs : 0 ≤ s) (hne : p ≠ q) :
    actual s p q = factor s p q := by
  have hd : (↑(p-q):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hc : (↑(p-q):ℂ) * Complex.I ≠ 0 := mul_ne_zero hd Complex.I_ne_zero
  have hn : (2 * (Real.pi:ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold actual KernelProduct.product
  simp_rw [FourierRows.correlation]
  rw [integral_const_mul]
  change (CountKernel.unitMass ℝ : ℂ) *
      (∫ x in Ico 0 s, FourierRows.phase x (q-p)) = _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hphase (x : ℝ) : FourierRows.phase x (q-p) =
      Complex.exp (((↑(p-q):ℂ) * Complex.I) * ↑x) := by
    unfold FourierRows.phase
    rw [Real.inner_apply]
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  rw [integral_exp_mul_complex hc]
  unfold CountKernel.unitMass factor
  simp only [Module.finrank_self, pow_one, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show ((↑(p-q):ℂ) * Complex.I) * ↑s = ↑(s*(p-q)) * Complex.I by push_cast; ring]
  field_simp [Complex.I_ne_zero, hd, hn, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  congr 1
  ring

theorem integrable {s : ℝ} (hs : 0 < s) (f g : Dom Γ) :
    Integrable (fun pq : ℝ × ℝ => factor s pq.1 pq.2 *
      (conj (f pq.1) * g pq.2)) square := by
  refine (actual_integrable s f g).congr ?_
  filter_upwards [off_diagonal] with pq hp
  rw [eval_actual hs.le hp]

theorem form {s : ℝ} (hs : 0 < s) (f g : Dom Γ) :
    ⟪f,Band.kernel Γ (segment 0 s) g⟫_ℂ =
      ∫ pq : ℝ × ℝ, factor s pq.1 pq.2 * (conj (f pq.1) * g pq.2) ∂square := by
  rw [actual_form]
  apply integral_congr_ae
  filter_upwards [off_diagonal] with pq hp
  rw [eval_actual hs.le hp]

#print axioms integrable
#print axioms form

end Continuum.HalfFinite
