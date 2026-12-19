module

public import Continuum.IntervalExterior

/-!
# Continuity of a fixed trace weight for strong resolvent convergence
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace
open Continuum.ResolventPath (res)
open Continuum.PencilBound (Effect lower)
open Continuum.Band (Window Dom)
open Continuum.SignedDuality (spec weightOf)
namespace Continuum.StrongSample

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B C : H →L[ℂ] H} {z : ℝ}

theorem bound (p : Effect A) (h : -1 < z) (x : H) :
    ‖res (z • A) x‖ ≤ (lower z)⁻¹ * ‖x‖ := by
  let y := res (z • A) x
  have c := PencilBound.positive h
  have e := DFunLike.congr_fun (Ring.mul_inverse_cancel (1+z • A)
    (PencilBound.invertible p h)) x
  change (1+z • A) y = x at e
  have w := PencilBound.form p y z
  rw [e] at w
  change ‖y‖ ≤ (lower z)⁻¹ * ‖x‖
  by_cases j : ‖y‖ = 0
  · rw [j]
    positivity
  have yp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (fun e => j e.symm)
  have d : ‖y‖ * lower z ≤ ‖x‖ := by
    apply (mul_le_mul_iff_of_pos_right yp).mp
    calc
      _ = ‖y‖^2 * lower z := by ring
      _ ≤ ‖⟪x,y⟫_ℂ‖ := w
      _ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm _ _
  rw [mul_comm, ← div_eq_mul_inv,le_div_iff₀ c]
  exact d

theorem difference (p : Effect A) (q : Effect B) (h : -1 < z) (x : H) :
    res (z • A) x - res (z • B) x =
      res (z • A) (z • (B (res (z • B) x) - A (res (z • B) x))) := by
  let y := res (z • B) x
  have by' := DFunLike.congr_fun (Ring.mul_inverse_cancel (1+z • B)
    (PencilBound.invertible q h)) x
  have ay' := DFunLike.congr_fun (Ring.inverse_mul_cancel (1+z • A)
    (PencilBound.invertible p h)) y
  change (1+z • B) y = x at by'
  change res (z • A) ((1+z • A) y) = y at ay'
  have e : x - (1+z • A) y = z • (B y-A y) := by
    rw [← by']
    change y + z • B y - (y + z • A y) = z • (B y - A y)
    rw [smul_sub]
    abel
  rw [← e,map_sub,ay']

variable {F : ℝ → H →L[ℂ] H}

theorem strong (p : ∀ s, Effect (F s)) (q : Effect B) (h : -1 < z)
    (l : ∀ x, Tendsto (fun s => F s x) atTop (𝓝 (B x))) (x : H) :
    Tendsto (fun s => res (z • F s) x) atTop (𝓝 (res (z • B) x)) := by
  let y := res (z • B) x
  have c := PencilBound.positive h
  have g : Tendsto (fun s => z • (B y - F s y)) atTop (𝓝 (0:H)) := by
    have k := (tendsto_const_nhds (x := B y)).sub (l y)
    simpa only [sub_self,smul_zero] using k.const_smul z
  rw [Metric.tendsto_nhds] at g ⊢
  intro ε a
  filter_upwards [g (ε * lower z) (mul_pos a c)] with s w
  rw [dist_eq_norm, sub_zero] at w
  rw [dist_eq_norm, difference (p s) q h x]
  change ‖res (z • F s) (z • (B y - F s y))‖ < ε
  calc
    _ ≤ (lower z)⁻¹ * ‖z • (B y - F s y)‖ := bound (p s) h _
    _ < (lower z)⁻¹ * (ε * lower z) :=
      mul_lt_mul_of_pos_left w (inv_pos.mpr c)
    _ = ε := by field_simp

theorem weighted (S : PositiveTrace.Spectrum C) (p : ∀ s, Effect (F s))
    (q : Effect B) (h : -1 < z)
    (l : ∀ x, Tendsto (fun s => F s x) atTop (𝓝 (B x))) :
    Tendsto (fun s => TraceWeight.pair S (res (z • F s)))
      atTop (𝓝 (TraceWeight.pair S (res (z • B)))) := by
  let f (s : ℝ) (i : S.I) :=
    (S.level i : ℂ) * ⟪S.basis i,res (z • F s) (S.basis i)⟫_ℂ
  let g (i : S.I) :=
    (S.level i : ℂ) * ⟪S.basis i,res (z • B) (S.basis i)⟫_ℂ
  have major (s : ℝ) (i : S.I) : ‖f s i‖ ≤ S.level i * (lower z)⁻¹ := by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (S.positive i)]
    apply mul_le_mul_of_nonneg_left _ (S.positive i)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [S.basis.orthonormal.norm_eq_one,one_mul]
    have k := bound (p s) h (S.basis i)
    simpa only [S.basis.orthonormal.norm_eq_one,mul_one] using k
  have lim (i : S.I) : Tendsto (fun s : ℝ => f s i) atTop (𝓝 (g i)) :=
    ((innerSL ℂ (S.basis i)).continuous.tendsto _ |>.comp
      (strong p q h l (S.basis i))).const_mul _
  have v := tendsto_tsum_of_dominated_convergence
    (S.finite.mul_right (lower z)⁻¹) lim (Eventually.of_forall major)
  change Tendsto (fun s : ℝ => ∑' i, f s i) atTop (𝓝 (∑' i, g i)) at v
  rw [show (∑' i, g i) = TraceWeight.pair S (res (z • B)) from
    (TraceWeight.value S _).tsum_eq] at v
  exact v.congr' (Eventually.of_forall fun s => (TraceWeight.value S _).tsum_eq)

theorem limit (Γ X : Window ℝ) {A : ℝ → Dom Γ →L[ℂ] Dom Γ}
    {B : Dom Γ →L[ℂ] Dom Γ} (p : ∀ s, Effect (A s)) (q : Effect B) (h : -1 < z)
    (l : ∀ x, Tendsto (fun s => A s x) atTop (𝓝 (B x))) :
    Tendsto (fun s => weightOf X Γ (res (z • A s))) atTop
      (𝓝 (weightOf X Γ (res (z • B)))) :=
  weighted (spec X Γ) p q h l

end Continuum.StrongSample
