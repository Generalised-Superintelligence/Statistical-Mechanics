module

public import Continuum.TestDerivative
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Interchanging the two contour integrals with a spectral shift
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole (line re im)
open Continuum.LogisticResolvent (den R scale slope)
open Continuum.LogisticTransform (ray path)
open Continuum.ResolventWeight (weight loss)
open Continuum.LogisticContour (Test)
open Continuum.LogisticTransform (path_finite ray_finite)
open Continuum.TestDerivative (kernel)
open Continuum.ShiftTransform (Shift G)
namespace Continuum.ShiftIntegral

def coefficient (μ : Measure ℝ) (g : ℝ → ℂ) (f : ℝ → ℝ) :=
  ∫ t, Complex.ofReal (deriv f t) * g t ∂μ

def integral (H : ℂ → ℂ) (u y : ℝ) (F : ℂ → ℂ) :=
  ∫ x, H (line x u) * F (line x y)

variable {μ : Measure ℝ} {g : ℝ → ℂ} {q w M : ℝ}
variable {H : ℂ → ℂ} {δ b C t y u : ℝ}

theorem finite (s : Shift μ g q M) (e : Test H δ b C) (a : q < b)
    (h : |u| ≤ δ) (p : |y| < Real.pi) :
    Integrable (Function.uncurry (fun t x => kernel H u y t x * g t)) (μ.prod volume) := by
  have z : Measurable (fun v : ℝ × ℝ => kernel H u y v.1 v.2 * g v.1) := by
    apply Measurable.mul _ (s.measurable.comp measurable_fst)
    refine Measurable.mul ((TestDerivative.along e h).measurable.comp measurable_snd) ?_
    unfold LogisticResolvent.slope den line
    fun_prop
  refine (s.weighted.mul_prod ((ray_finite (sub_pos.mpr a)).const_mul (C*loss |y|))).mono'
    z.aestronglyMeasurable ?_
  have v : ∀ᵐ r : ℝ × ℝ ∂μ.prod volume, r.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae s.supported
  filter_upwards [v] with r k
  rw [Function.uncurry_apply_pair]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (TestDerivative.pointwise e h p k r.2
    (Ioo_subset_Icc_self s.order)) (norm_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem exchange [SFinite μ] (s : Shift μ g q M) (e : Test H δ b C) (a : q < b)
    (h : |u| ≤ δ) (p : |y| < Real.pi) :
    (∫ t, (∫ x, kernel H u y t x) * g t ∂μ) = integral H u y (G μ g) := by
  have j := integral_integral_swap (finite s e a h p)
  simp_rw [integral_mul_const] at j
  rw [j,integral]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  simp_rw [kernel,mul_assoc,integral_const_mul]
  rfl

theorem formula [SFinite μ] {α : ℝ} (s : Shift μ g q M)
    (e : Test (RenyiStrip.H α) δ b C) (a : q < b) :
    Integrable (fun t => Complex.ofReal (deriv (Renyi.entropy α) t) * g t) μ ∧
    2*Real.pi*I*coefficient μ g (Renyi.entropy α) =
      integral (RenyiStrip.H α) δ (δ-Real.pi) (G μ g) -
      integral (RenyiStrip.H α) (-δ) (Real.pi-δ) (G μ g) := by
  have m : |Real.pi-δ| < Real.pi := by
    rw [abs_of_pos (sub_pos.mpr e.narrow)]
    exact sub_lt_self _ e.width
  have v : |δ-Real.pi| < Real.pi := by rwa [abs_sub_comm]
  have u : |δ| ≤ δ := (abs_of_pos e.width).le
  have l : |-δ| ≤ δ := by rwa [abs_neg]
  have w := (finite s e a u v).integral_prod_left
  have r := (finite s e a l m).integral_prod_left
  simp only [Function.uncurry_apply_pair,integral_mul_const] at w r
  have c := w.sub r
  have p : (fun t => (∫ x, kernel (RenyiStrip.H α) δ (δ-Real.pi) t x) * g t -
      (∫ x, kernel (RenyiStrip.H α) (-δ) (Real.pi-δ) t x) * g t) =ᵐ[μ]
      fun t => 2*Real.pi*I * (Complex.ofReal (deriv (Renyi.entropy α) t) * g t) := by
    filter_upwards [s.supported] with t k
    rw [← sub_mul,TestDerivative.formula e k,mul_assoc]
  have nz : (2*Real.pi*I:ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  constructor
  · have f := (c.congr p).const_mul (2*Real.pi*I:ℂ)⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ nz,one_mul] using f
  rw [← exchange s e a u v,← exchange s e a l m,← integral_sub w r,
    integral_congr_ae p,integral_const_mul]
  rfl

end Continuum.ShiftIntegral
