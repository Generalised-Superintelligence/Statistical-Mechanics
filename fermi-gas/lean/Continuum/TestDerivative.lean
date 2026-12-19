module

public import Continuum.ShiftTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Differentiating the two resolvent integrals on the open interval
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
namespace Continuum.TestDerivative

def kernel (H : ℂ → ℂ) (u y t x : ℝ) :=
  H (line x u) * LogisticResolvent.slope (line x y) t

variable {H : ℂ → ℂ} {δ b C t y u : ℝ}

theorem along (e : Test H δ b C) (h : |u| ≤ δ) : Continuous fun x => H (line x u) := by
  exact continuous_iff_continuousAt.mpr (fun x =>
    (e.analytic (line x u) (by simpa)).continuousAt.comp (f := fun s => line s u)
      (show ContinuousAt (fun s => line s u) x by unfold line; fun_prop))

theorem pointwise (e : Test H δ b C) (h : |u| ≤ δ) (p : |y| < Real.pi)
    (k : t ∈ Ioo (0:ℝ) 1) (x : ℝ) {q : ℝ} (r : q ∈ Icc (0:ℝ) 1) :
    ‖kernel H u y t x‖ ≤ C * loss |y| * ray (b-q) x * weight q t := by
  have w := e.decay (line x u) (by simpa)
  rw [re] at w
  have a := ResolventWeight.bound (z := line x y) k (by rw [im]) p r
  rw [re] at a
  rw [kernel,norm_mul]
  refine (mul_le_mul w a (norm_nonneg _) (mul_nonneg e.bound (Real.exp_nonneg _))).trans ?_
  rw [ray,show -((b-q)*|x|) = -(b*|x|)+q*|x| by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem derivative (e : Test H δ b C) (h : |u| ≤ δ) (p : |y| < Real.pi)
    (k : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ x, path H u y s x) (∫ x, kernel H u y t x) t := by
  have c : ContinuousAt (weight 0) t := by
    have a : weight 0 = fun s => (s*(1-s))⁻¹ := by
      funext s
      rw [weight,zero_sub,Real.rpow_neg_one]
    rw [a]
    exact ContinuousAt.inv₀ (by fun_prop) (ResolventWeight.both k).ne'
  let U := Ioo (0:ℝ) 1 ∩ {s | weight 0 s < weight 0 t + 1}
  have j : U ∈ 𝓝 t :=
    inter_mem (Ioo_mem_nhds k.1 k.2) (c (gt_mem_nhds (lt_add_one _)))
  have m : Measurable (kernel H u y t) := by
    refine (along e h).measurable.mul ?_
    unfold LogisticResolvent.slope den line
    fun_prop
  have l : Integrable (fun x => C * loss |y| * ray b x * (weight 0 t + 1)) :=
    ((ray_finite e.rate).const_mul _).mul_const _
  have v : ∀ᵐ x : ℝ, ∀ s ∈ U, ‖kernel H u y s x‖ ≤
      C * loss |y| * ray b x * (weight 0 t + 1) := by
    refine ae_of_all _ (fun x s hs => ?_)
    have a := pointwise e h p hs.1 x (left_mem_Icc.mpr zero_le_one)
    rw [sub_zero] at a
    have r := e.bound
    exact a.trans (mul_le_mul_of_nonneg_left (le_of_lt hs.2) (by unfold loss ray; positivity))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := path H u y) (F' := kernel H u y) j ?_ (path_finite e h p (Ioo_subset_Icc_self k))
    m.aestronglyMeasurable v l ?_).2
  · filter_upwards [j] with s hs
    exact (path_finite e h p (Ioo_subset_Icc_self hs.1)).aestronglyMeasurable
  · refine ae_of_all _ (fun x s hs => ?_)
    exact (LogisticResolvent.derivative (z := line x y) (by simpa)
      (Ioo_subset_Icc_self hs.1)).const_mul _

theorem entropy (k : t ∈ Ioo (0:ℝ) 1) (α : ℝ) :
    DifferentiableAt ℝ (Renyi.entropy α) t := by
  have a := k.1
  have f := sub_pos.mpr k.2
  have n := (add_pos (Real.rpow_pos_of_pos a α) (Real.rpow_pos_of_pos f α)).ne'
  by_cases j : α = 1
  · rw [show Renyi.entropy α = fun t => -(t*Real.log t)-(1-t)*Real.log (1-t)
      by funext t; simp [Renyi.entropy,j]]
    fun_prop (disch := positivity)
  rw [show Renyi.entropy α = fun t => Real.log (t^α+(1-t)^α)/(1-α)
    by funext t; simp [Renyi.entropy,j]]
  have r : 1-α ≠ 0 := sub_ne_zero.mpr (Ne.symm j)
  fun_prop (disch := first | assumption | positivity)

theorem formula {α : ℝ} (e : Test (RenyiStrip.H α) δ b C)
    (k : t ∈ Ioo (0:ℝ) 1) :
    (∫ x, kernel (RenyiStrip.H α) δ (δ-Real.pi) t x) -
      (∫ x, kernel (RenyiStrip.H α) (-δ) (Real.pi-δ) t x) =
      2*Real.pi*I*Complex.ofReal (deriv (Renyi.entropy α) t) := by
  have m : |Real.pi-δ| < Real.pi := by
    rw [abs_of_pos (sub_pos.mpr e.narrow)]
    exact sub_lt_self _ e.width
  have f := (derivative e (abs_of_pos e.width).le
    (by rwa [abs_sub_comm] : |δ-Real.pi| < Real.pi) k).sub
    (derivative e (by rw [abs_neg,abs_of_pos e.width] : |-δ| ≤ δ) m k)
  have g := (entropy k α).hasDerivAt.ofReal_comp.const_mul (2*Real.pi*I)
  refine f.unique (g.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds k.1 k.2] with s j
  exact (LogisticTransform.formula e j).trans (by rw [RenyiTransform.value j])

end Continuum.TestDerivative
