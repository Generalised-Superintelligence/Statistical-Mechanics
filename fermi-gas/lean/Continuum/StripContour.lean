module

public import Continuum.ContourMass

/-!
# Moving an integrable horizontal difference across an unbounded strip
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
open Continuum.ContourMass (jump)
namespace Continuum.StripContour

def vertical (F : ℂ → ℂ) (δ x : ℝ) := ∫ y in -δ..δ, F (line x y)

variable {F : ℂ → ℂ} {δ : ℝ}

theorem rectangle (p : 0 < δ)
    (d : ∀ z : ℂ, |z.im| ≤ δ → DifferentiableAt ℂ F z) (a b : ℝ) :
    ∫ x in a..b, jump F δ x = I * vertical F δ b - I * vertical F δ a := by
  have e (z : ℂ) (h : z ∈ Set.uIcc (line a (-δ)).re (line b δ).re ×ℂ
      Set.uIcc (line a (-δ)).im (line b δ).im) : DifferentiableAt ℂ F z := by
    apply d
    simpa only [im,uIcc_of_le (neg_le_self p.le),mem_preimage,mem_Icc,← abs_le] using h.2
  have w := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (line a (-δ)) (line b δ) (fun z h => (e z h).differentiableWithinAt)
  simp only [re,im,smul_eq_mul] at w
  have k (y : ℝ) (t : |y| ≤ δ) : Continuous (fun x => F (line x y)) := by
    exact continuous_iff_continuousAt.mpr (fun x =>
      (d _ (by simpa using t : |(line x y).im| ≤ δ)).continuousAt.comp (f := fun u => line u y)
        (show ContinuousAt (fun u => line u y) x by unfold line; fun_prop))
  unfold jump vertical
  rw [intervalIntegral.integral_sub
    ((k δ (abs_of_pos p).le).intervalIntegrable _ _)
    ((k (-δ) (by rw [abs_neg,abs_of_pos p])).intervalIntegrable _ _)]
  unfold line
  linear_combination (norm := abel) - w

theorem translate (p : 0 < δ)
    (d : ∀ z : ℂ, |z.im| ≤ δ → DifferentiableAt ℂ F z)
    (i : Integrable (jump F δ))
    (l : Tendsto (vertical F δ) atBot (𝓝 0))
    (r : Tendsto (vertical F δ) atTop (𝓝 0)) :
    ∫ x, jump F δ x = 0 := by
  have t := intervalIntegral_tendsto_integral i tendsto_neg_atTop_atBot tendsto_id
  have s := (r.const_mul I).sub ((l.comp tendsto_neg_atTop_atBot).const_mul I)
  rw [mul_zero,sub_zero] at s
  exact tendsto_nhds_unique t (s.congr (fun x => (rectangle p d (-x) x).symm))

theorem ends {l : Filter ℝ} {r : ℝ → ℝ} (p : 0 < δ) (k : Tendsto r l (𝓝 0))
    (b : ∀ᶠ x in l, ∀ y, |y| ≤ δ → ‖F (line x y)‖ ≤ r x) :
    Tendsto (vertical F δ) l (𝓝 0) := by
  have t := k.mul_const |δ - -δ|
  rw [zero_mul] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [b] with x h
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_le (neg_le_self p.le)] at hy
  exact h y (abs_le.mpr ⟨hy.1.le,hy.2⟩)

end Continuum.StripContour
