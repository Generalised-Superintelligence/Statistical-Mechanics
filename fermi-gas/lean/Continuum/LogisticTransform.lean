module

public import Continuum.LogisticResolvent

/-!
# An exact pair of resolvent integrals for any analytic strip test
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
open Continuum.ContourMass (jump)
open Continuum.LogisticContour (Test)
open Continuum.LogisticResolvent
namespace Continuum.LogisticTransform

def ray (b x : ℝ) := Real.exp (-(b*|x|))

theorem ray_finite {b : ℝ} (k : 0 < b) : Integrable (ray b) := by
  rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic k 0).congr_fun ?_ measurableSet_Iic
    intro x h
    simp [ray,abs_of_nonpos (show x ≤ 0 from h)]
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr k) 0).congr_fun ?_ measurableSet_Ioi
    intro x h
    simp [ray,abs_of_pos (show 0 < x from h)]

def path (H : ℂ → ℂ) (δ y t x : ℝ) := H (line x δ) * R (line x y) t

variable {H : ℂ → ℂ} {δ b C t y u : ℝ}

theorem path_finite (e : Test H δ b C) (h : |u| ≤ δ)
    (m : |y| < Real.pi) (j : t ∈ Icc (0:ℝ) 1) :
    Integrable (path H u y t) := by
  have g : Continuous fun x => H (line x u) := by
    exact continuous_iff_continuousAt.mpr (fun x =>
      (e.analytic (line x u) (by simpa)).continuousAt.comp (f := fun s => line s u)
        (show ContinuousAt (fun s => line s u) x by unfold line; fun_prop))
  refine (((ray_finite e.rate).const_mul C).mul_const (Real.cos (|y|/2))⁻¹).mono'
    (g.mul (LogisticResolvent.continuous m j)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [path,norm_mul]
  have r := e.decay (line x u) (by simpa)
  rw [re] at r
  exact mul_le_mul r (bounded (by rw [im]) m j) (norm_nonneg _)
    (mul_nonneg e.bound (Real.exp_nonneg _))

def logit (t : ℝ) := Real.log (t/(1-t))

theorem inverse (k : t ∈ Ioo (0:ℝ) 1) :
    Real.exp (logit t) = t/(1-t) :=
  Real.exp_log (div_pos k.1 (sub_pos.mpr k.2))

theorem rotate {z s : ℂ} (k : t ∈ Ioo (0:ℝ) 1) (a : Complex.exp s = -Complex.exp z) :
    R s t = 1 / (1 - translated (logit t) z) := by
  have r : (t:ℂ) ≠ 0 := by exact_mod_cast k.1.ne'
  have u : 1-(t:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr k.2).ne'
  have j : den s t = (t:ℂ) * (1 - translated (logit t) z) := by
    rw [den,a,translated,Complex.exp_sub,← Complex.ofReal_exp,inverse k]
    push_cast
    field_simp
    ring
  rw [R,j]
  simpa only [mul_one] using mul_div_mul_left (1:ℂ) (1-translated (logit t) z) r

theorem pair (k : t ∈ Ioo (0:ℝ) 1) (H : ℂ → ℂ) (δ x : ℝ) :
    jump (fun z => H z / (1-translated (logit t) z)) δ x =
      path H δ (δ-Real.pi) t x - path H (-δ) (Real.pi-δ) t x := by
  have hi : Complex.exp (line x (δ-Real.pi)) = -Complex.exp (line x δ) := by
    rw [show line x (δ-Real.pi) = line x δ + -(Real.pi*I) by unfold line;push_cast;ring,
      Complex.exp_add,Complex.exp_neg_pi_mul_I,mul_neg_one]
  have lo : Complex.exp (line x (Real.pi-δ)) = -Complex.exp (line x (-δ)) := by
    rw [show line x (Real.pi-δ) = line x (-δ) + Real.pi*I by unfold line;push_cast;ring,
      Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  unfold path jump
  rw [rotate k hi,rotate k lo,mul_one_div,mul_one_div]

theorem formula (e : Test H δ b C) (k : t ∈ Ioo (0:ℝ) 1) :
    (∫ x, path H δ (δ-Real.pi) t x) - (∫ x, path H (-δ) (Real.pi-δ) t x) =
      2*Real.pi*I*H (logit t) := by
  have m : |Real.pi-δ| < Real.pi := by
    rw [abs_of_pos (sub_pos.mpr e.narrow)]
    exact sub_lt_self _ e.width
  have h := path_finite e (abs_of_pos e.width).le (by rwa [abs_sub_comm] : |δ-Real.pi| < Real.pi)
    (Ioo_subset_Icc_self k)
  have l := path_finite e (by rw [abs_neg,abs_of_pos e.width] : |-δ| ≤ δ)
    m (Ioo_subset_Icc_self k)
  rw [← integral_sub h l]
  simp_rw [← pair k]
  apply LogisticContour.identity e
  exact (h.sub l).congr (ae_of_all _ fun x => (pair k H δ x).symm)

end Continuum.LogisticTransform
