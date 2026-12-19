module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal Classical Topology
open Filter ContinuousLinearMap InnerProductSpace

namespace Lattice.SectorInverse

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Uniform coercivity of an operator after multiplication by a unit phase. -/
structure Sector (T : E →L[ℂ] E) (w : ℂ) (c : ℝ) : Prop where
  phase : ‖w‖ = 1
  positive : 0 < c
  lower : ∀ x : E, c * ‖x‖ ^ 2 ≤ (inner ℂ x ((w • T) x)).re

theorem inner_bound {T : E →L[ℂ] E} {w : ℂ} {c : ℝ} (h : Sector T w c) (x : E) :
    c * ‖x‖ ^ 2 ≤ ‖inner ℂ x (T x)‖ := by
  have q := (h.lower x).trans (Complex.re_le_norm _)
  rwa [smul_apply, inner_smul_right, norm_mul, h.phase, one_mul] at q

theorem bounded_below {T : E →L[ℂ] E} {w : ℂ} {c : ℝ} (h : Sector T w c) (x : E) :
    c * ‖x‖ ≤ ‖T x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  apply (mul_le_mul_iff_of_pos_left hp).mp
  calc
    ‖x‖ * (c * ‖x‖) = c * ‖x‖ ^ 2 := by ring
    _ ≤ ‖inner ℂ x (T x)‖ := inner_bound h x
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _

variable [CompleteSpace E]

/-- Coercivity implies surjectivity as well as injectivity on a Hilbert space. -/
theorem isUnit {T : E →L[ℂ] E} {w : ℂ} {c : ℝ} (h : Sector T w c) : IsUnit T := by
  refine isUnit_of_forall_le_norm_inner_map T (c := ⟨c, h.positive.le⟩) h.positive (fun x ↦ ?_)
  rw [norm_inner_symm, mul_comm]
  exact inner_bound h x

theorem inverse_bound {T : E →L[ℂ] E} {w : ℂ} {c : ℝ} (h : Sector T w c) (x : E) :
    ‖Ring.inverse T x‖ ≤ c⁻¹ * ‖x‖ := by
  have hc := bounded_below h (Ring.inverse T x)
  have e := DFunLike.congr_fun (Ring.mul_inverse_cancel T (isUnit h)) x
  change T (Ring.inverse T x) = x at e
  rw [e] at hc
  rw [← div_eq_inv_mul, le_div_iff₀ h.positive, mul_comm]
  exact hc

theorem norm_inverse_le {T : E →L[ℂ] E} {w : ℂ} {c : ℝ} (h : Sector T w c) :
    ‖Ring.inverse T‖ ≤ c⁻¹ :=
  opNorm_le_bound _ (inv_nonneg.mpr h.positive.le) (inverse_bound h)

omit [CompleteSpace E] in
/-- Pointwise resolvent identity for two invertible operators. -/
theorem inverse_difference {T U : E →L[ℂ] E} (hT : IsUnit T) (hU : IsUnit U) (x : E) :
    Ring.inverse T x - Ring.inverse U x =
      Ring.inverse T (U (Ring.inverse U x) - T (Ring.inverse U x)) := by
  have h1 := DFunLike.congr_fun (Ring.mul_inverse_cancel U hU) x
  have h2 := DFunLike.congr_fun (Ring.inverse_mul_cancel T hT) (Ring.inverse U x)
  change U (Ring.inverse U x) = x at h1
  change Ring.inverse T (T (Ring.inverse U x)) = Ring.inverse U x at h2
  rw [h1, map_sub, h2]

/-- Strong convergence of uniformly coercive operators implies strong
convergence of their bounded inverses. -/
theorem tendsto_inverse {T : κ → E →L[ℂ] E} {U : E →L[ℂ] E} {l : Filter κ}
    {w : ℂ} {c : ℝ} (hT : ∀ k, Sector (T k) w c) (hU : Sector U w c)
    (h : ∀ x, Tendsto (fun k ↦ T k x) l (𝓝 (U x))) (x : E) :
    Tendsto (fun k ↦ Ring.inverse (T k) x) l (𝓝 (Ring.inverse U x)) := by
  let y := Ring.inverse U x
  have hy : Tendsto (fun k ↦ U y - T k y) l (𝓝 (0 : E)) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := U y)).sub (h y)
  rw [Metric.tendsto_nhds] at hy ⊢
  intro ε hε
  filter_upwards [hy (ε * c) (mul_pos hε hU.positive)] with k hk
  rw [dist_eq_norm, sub_zero] at hk
  rw [dist_eq_norm, inverse_difference (isUnit (hT k)) (isUnit hU)]
  calc
    _ ≤ c⁻¹ * ‖U y - T k y‖ := inverse_bound (hT k) _
    _ < c⁻¹ * (ε * c) := mul_lt_mul_of_pos_left hk (inv_pos.mpr hU.positive)
    _ = ε := by field_simp [hU.positive.ne']

omit [CompleteSpace E] in
/-- Uniform rotated coercivity is preserved by strong convergence along a
nontrivial filter. -/
theorem sector_limit {T : κ → E →L[ℂ] E} {U : E →L[ℂ] E} {l : Filter κ} [l.NeBot]
    {w : ℂ} {c : ℝ} (hT : ∀ k, Sector (T k) w c)
    (h : ∀ x, Tendsto (fun k ↦ T k x) l (𝓝 (U x))) : Sector U w c := by
  have hn : Nonempty κ := Filter.NeBot.nonempty l
  obtain ⟨k⟩ := hn
  refine ⟨(hT k).phase, (hT k).positive, fun x ↦ ?_⟩
  have h1 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x)) ((h x).const_smul w)
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  apply ge_of_tendsto h2
  filter_upwards with k
  exact (hT k).lower x

end Lattice.SectorInverse
