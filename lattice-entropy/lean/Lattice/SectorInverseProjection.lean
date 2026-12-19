module

public import Lattice.SectorInverse

@[expose] public section

noncomputable section

open scoped InnerProductSpace Classical Topology
open ContinuousLinearMap InnerProductSpace Filter

namespace Lattice.SectorInverse

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Extend a compression by the identity on the orthogonal complement. -/
def padded (P T : E →L[ℂ] E) : E →L[ℂ] E := 1 - P + P * T * P

/-- Orthogonally padding a compressed sectorial operator preserves its
coercivity constant whenever the rotated identity satisfies the same bound. -/
theorem sector_padded {P T : E →L[ℂ] E} {w : ℂ} {c : ℝ}
    (hT : Sector T w c) (hP : P.adjoint = P) (hPP : P * P = P) (hc : c ≤ w.re) :
    Sector (padded P T) w c := by
  refine ⟨hT.phase, hT.positive, fun x ↦ ?_⟩
  let q := x - P x
  have hs : P (P x) = P x := DFunLike.congr_fun hPP x
  have hpq : P q = 0 := by
    simp [q, hs]
  have ho : inner ℂ (P x) q = 0 := by
    rw [← hP, adjoint_inner_left, hpq, inner_zero_right]
  have hx : P x + q = x := by simp [q]
  have hnorm : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖q‖ ^ 2 := by
    conv_lhs => rw [← hx]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  have hq : inner ℂ x q = inner ℂ q q := by
    conv_lhs => rw [← hx, inner_add_left, ho, zero_add]
  have hinner : inner ℂ x (padded P T x) =
      inner ℂ q q + inner ℂ (P x) (T (P x)) := by
    change inner ℂ x (q + P (T (P x))) = _
    rw [inner_add_right, hq, ← adjoint_inner_left, hP]
  have hq' : (w * inner ℂ q q).re = w.re * ‖q‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, pow_two]
  have hp : c * ‖P x‖ ^ 2 ≤ (w * inner ℂ (P x) (T (P x))).re := by
    simpa only [smul_apply, inner_smul_right] using hT.lower (P x)
  have hqbound := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖q‖)
  rw [smul_apply, inner_smul_right, hinner, mul_add, Complex.add_re, hq', hnorm, mul_add]
  linarith

theorem padded_isUnit {P T : E →L[ℂ] E} {w : ℂ} {c : ℝ}
    (hT : Sector T w c) (hP : P.adjoint = P) (hPP : P * P = P) (hc : c ≤ w.re) :
    IsUnit (padded P T) := isUnit (sector_padded hT hP hPP hc)

theorem padded_inverse_bound {P T : E →L[ℂ] E} {w : ℂ} {c : ℝ}
    (hT : Sector T w c) (hP : P.adjoint = P) (hPP : P * P = P) (hc : c ≤ w.re) :
    ‖Ring.inverse (padded P T)‖ ≤ c⁻¹ := norm_inverse_le (sector_padded hT hP hPP hc)

/-- Orthogonal projections are contractive, including the zero projection. -/
theorem projection_norm {P : E →L[ℂ] E} (hP : P.adjoint = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  have hpx : P (P x) = P x := DFunLike.congr_fun hPP x
  have hh : inner ℂ (P x) (P x) = inner ℂ x (P x) := by
    conv_lhs => rw [← hP, adjoint_inner_left]
    rw [hP, hpx]
  have h1 : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
    calc
      _ = ‖inner ℂ (P x) (P x)‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖inner ℂ x (P x)‖ := by rw [hh]
      _ ≤ ‖x‖ * ‖P x‖ := norm_inner_le_norm _ _
  simp only [one_mul]
  by_cases h0 : ‖P x‖ = 0
  · simp [h0]
  have hp : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  exact (mul_le_mul_iff_of_pos_right hp).mp (by simpa only [pow_two] using h1)

omit [CompleteSpace E] in
/-- Joint strong convergence on moving input vectors, with a uniform
operator norm bound. -/
theorem tendsto_apply_bounded {T : κ → E →L[ℂ] E} {U : E →L[ℂ] E} {l : Filter κ}
    {f : κ → E} {v : E} (hT : ∀ x, Tendsto (fun k ↦ T k x) l (𝓝 (U x)))
    (hf : Tendsto f l (𝓝 v)) {C : ℝ} (hC : 0 < C) (hb : ∀ k, ‖T k‖ ≤ C) :
    Tendsto (fun k ↦ T k (f k)) l (𝓝 (U v)) := by
  rw [Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  filter_upwards [hf (ε / (2 * C)) (by positivity), Metric.tendsto_nhds.mp (hT v) (ε / 2) (by positivity)] with k hk hk'
  have hd : dist (T k (f k)) (T k v) ≤ C * dist (f k) v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((T k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))
  have he : C * dist (f k) v < ε / 2 := by
    calc
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hk hC
      _ = ε / 2 := by field_simp
  exact (dist_triangle _ (T k v) _).trans_lt (by linarith)

/-- Strong limits commute with padding when the projections and operators
vary strongly and the operators are uniformly bounded. -/
theorem tendsto_padded {P T : κ → E →L[ℂ] E} {Q U : E →L[ℂ] E} {l : Filter κ}
    (hp : ∀ x, Tendsto (fun k ↦ P k x) l (𝓝 (Q x)))
    (ht : ∀ x, Tendsto (fun k ↦ T k x) l (𝓝 (U x)))
    (hP : ∀ k, (P k).adjoint = P k) (hPP : ∀ k, P k * P k = P k)
    {C : ℝ} (hC : 0 < C) (hb : ∀ k, ‖T k‖ ≤ C) (x : E) :
    Tendsto (fun k ↦ padded (P k) (T k) x) l (𝓝 (padded Q U x)) := by
  have h1 := tendsto_apply_bounded ht (hp x) hC hb
  have h2 := tendsto_apply_bounded hp h1 zero_lt_one (fun k ↦ projection_norm (hP k) (hPP k))
  exact (tendsto_const_nhds.sub (hp x)).add h2

theorem tendsto_padded_inverse {P T : κ → E →L[ℂ] E} {Q U : E →L[ℂ] E} {l : Filter κ}
    (hp : ∀ x, Tendsto (fun k ↦ P k x) l (𝓝 (Q x)))
    (ht : ∀ x, Tendsto (fun k ↦ T k x) l (𝓝 (U x)))
    (hP : ∀ k, (P k).adjoint = P k) (hPP : ∀ k, P k * P k = P k)
    (hQ : Q.adjoint = Q) (hQQ : Q * Q = Q)
    {C : ℝ} (hC : 0 < C) (hb : ∀ k, ‖T k‖ ≤ C)
    {w : ℂ} {c : ℝ} (hT : ∀ k, Sector (T k) w c) (hU : Sector U w c) (hc : c ≤ w.re)
    (x : E) :
    Tendsto (fun k ↦ Ring.inverse (padded (P k) (T k)) x) l (𝓝 (Ring.inverse (padded Q U) x)) :=
  tendsto_inverse (fun k ↦ sector_padded (hT k) (hP k) (hPP k) hc)
    (sector_padded hU hQ hQQ hc) (tendsto_padded hp ht hP hPP hC hb) x

end Lattice.SectorInverse
