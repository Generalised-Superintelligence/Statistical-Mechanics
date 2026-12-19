module

public import Continuum.ShiftIntegral

/-!
# A power error for Rényi tests from a real-line error for the transform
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
namespace Continuum.ContourRate

variable {H F : ℂ → ℂ} {δ b C u β A : ℝ}

theorem integral (e : Test H δ b C) (h : |u| ≤ δ) (p : β < b) {y : ℝ}
    (m : ∀ x, ‖F (line x y)‖ ≤ Real.exp (A + β*|x|)) :
    ‖ShiftIntegral.integral H u y F‖ ≤ C * Real.exp A * (∫ x, ray (b-β) x) := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ray_finite (sub_pos.mpr p)).const_mul _) ?_
  refine ae_of_all _ (fun x => ?_)
  rw [norm_mul]
  have s := e.decay (line x u) (by simpa)
  rw [re] at s
  refine (mul_le_mul s (m x) (norm_nonneg _) (mul_nonneg e.bound (Real.exp_nonneg _))).trans ?_
  rw [ray,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

theorem rate {α : ℝ} (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ (k m A M : ℝ), 0 < k → 0 ≤ m →
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ} {r : ℝ}, 0 < r →
        Shift μ g q M →
        (∀ s : ℝ, ‖G μ g s‖ ≤ Real.exp (A - k*Real.log r + m*|s|)) →
        Integrable (fun t => Complex.ofReal (deriv (Renyi.entropy α) t) * g t) μ ∧
        ‖ShiftIntegral.coefficient μ g (Renyi.entropy α)‖ ≤ K*r^(-η) := by
  obtain ⟨δ,b,C,e⟩ := RenyiStrip.test p
  obtain ⟨q,g,h⟩ := exists_between (lt_min e.rate (zero_lt_one' ℝ))
  obtain ⟨β,l,v⟩ := exists_between (h.trans_le (min_le_left ..))
  refine ⟨q,⟨g,h.trans_le (min_le_right ..)⟩,?_⟩
  intro k m A M a c
  obtain ⟨w,θ,f,j,t,n,rwθ,i⟩ := StripTransfer.height
    (sub_pos.mpr e.narrow) (sub_lt_self Real.pi e.width) c g.le l
  let B := loss w * M
  let P := StripTransfer.cost A B m q w θ
  let J := ∫ x, ray (b-β) x
  have jp : 0 ≤ J := integral_nonneg (fun x => Real.exp_nonneg _)
  have cp := e.bound
  refine ⟨k*(1-θ),2*C*Real.exp P*J/(2*Real.pi),mul_pos a (sub_pos.mpr n),
    by positivity,?_⟩
  intro μ _ g' r z s d
  have outer (x : ℂ) (o : |x.im| ≤ |w|) :
      ‖G μ g' x‖ ≤ Real.exp (B + q*|x.re|) := by
    rw [abs_of_pos f] at o
    rw [Real.exp_add]
    exact (ShiftTransform.bound s o j).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp B] : B ≤ Real.exp B) (Real.exp_nonneg _))
  have real (x : ℂ) (o : x.im = 0) :
      ‖G μ g' x‖ ≤ Real.exp (A - k*Real.log r + m*|x.re|) := by
    have u : (x.re:ℂ) = x := Complex.ext rfl o.symm
    exact u ▸ d x.re
  have inside {y w' : ℝ} (u : |w'| = |w|) (eq : w'*θ=y) (x : ℝ) :
      ‖G μ g' (line x y)‖ ≤ Real.exp (P-k*(1-θ)*Real.log r+β*|x|) :=
    StripTransfer.interpolate c g.le u eq ⟨t.le,n.le⟩ i.le
      (fun _ k' => ShiftTransform.holomorphic s
        (by rw [abs_of_pos f] at k'; exact k'.trans_lt j)) real outer x
  have up := integral e (abs_of_pos e.width).le v (inside (abs_neg w)
    (show -w*θ = δ-Real.pi by rw [neg_mul,rwθ,neg_sub]))
  have down := integral e (by rw [abs_neg,abs_of_pos e.width] : |-δ| ≤ δ) v (inside rfl rwθ)
  obtain ⟨int,id⟩ := ShiftIntegral.formula s e (h.trans_le (min_le_left ..))
  refine ⟨int,?_⟩
  have x := (norm_sub_le ..).trans (add_le_add up down)
  rw [← id,norm_mul,norm_mul,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,mul_one] at x
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*Real.pi),mul_comm,
    Real.rpow_def_of_pos z,show Real.log r * -(k*(1-θ)) = -(k*(1-θ)*Real.log r) by ring]
  refine x.trans ?_
  rw [sub_eq_add_neg P,Real.exp_add]
  unfold J
  exact le_of_eq (by ring)

end Continuum.ContourRate
