module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Strong convergence of exponential tests

Uniform contractivity gives a summable bound on every series term.
The resulting strong convergence also applies to the derivative test.
-/

@[expose] public section
noncomputable section
open Filter NormedSpace
open scoped Topology
namespace Lattice.LayerSlope

variable {H α : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem apply_strong_limit {A : α → H →L[ℂ] H} {B : H →L[ℂ] H} {l : Filter α}
    {u : α → H} {v : H} (hu : Tendsto u l (𝓝 v))
    (hA : ∀ x, Tendsto (fun n => A n x) l (𝓝 (B x))) (hb : ∀ n, ‖A n‖ ≤ 1) :
    Tendsto (fun n => A n (u n)) l (𝓝 (B v)) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  have h₁ := hu (ε/2) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp (hA v) (ε/2) (by positivity)
  filter_upwards [h₁, h₂] with n hn hn'
  have h₃ : dist (A n (u n)) (A n v) ≤ dist (u n) v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((A n).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hb n) (norm_nonneg (u n-v)))
  exact (dist_triangle _ (A n v) _).trans_lt (by linarith)

omit [CompleteSpace H] in
theorem strong_pow_limit {A : α → H →L[ℂ] H} {B : H →L[ℂ] H} {l : Filter α}
    (hA : ∀ x, Tendsto (fun n => A n x) l (𝓝 (B x))) (hb : ∀ n, ‖A n‖ ≤ 1)
    (m : ℕ) (x : H) : Tendsto (fun n => (A n ^ m) x) l (𝓝 ((B ^ m) x)) := by
  induction m with
  | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => x) l (𝓝 x))
  | succ m ih =>
    simp only [pow_succ']
    change Tendsto (fun n => A n ((A n ^ m) x)) l (𝓝 (B ((B ^ m) x)))
    exact apply_strong_limit ih hA hb

omit [CompleteSpace H] in
theorem pow_apply_bound (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (m : ℕ) (x : H) :
    ‖(A ^ m) x‖ ≤ ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change ‖A ((A ^ m) x)‖ ≤ _
    exact (A.le_opNorm _).trans ((by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg ((A^m) x)) :
      ‖A‖ * ‖(A^m) x‖ ≤ ‖(A^m) x‖).trans ih)

theorem exponential_apply_series (A : H →L[ℂ] H) (z : ℂ) (x : H) :
    exp (z • A) x = ∑' m : ℕ, (((m.factorial : ℂ)⁻¹ * z^m) • ((A^m) x)) := by
  have h := (ContinuousLinearMap.apply ℂ H x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • A))
  have he := h.tsum_eq.symm
  change exp (z • A) x = ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ • ((z • A)^m)) x at he
  rw [he]
  apply tsum_congr; intro m
  rw [smul_pow, smul_apply, smul_apply, smul_smul]

theorem strong_exp_limit {A : α → H →L[ℂ] H} {B : H →L[ℂ] H} {l : Filter α}
    (hA : ∀ x, Tendsto (fun n => A n x) l (𝓝 (B x))) (hb : ∀ n, ‖A n‖ ≤ 1)
    (z : ℂ) (x : H) : Tendsto (fun n => exp (z • A n) x) l (𝓝 (exp (z • B) x)) := by
  simp only [exponential_apply_series]
  apply tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ => (‖z‖^m / (m.factorial:ℝ)) * ‖x‖)
  · exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable.mul_right ‖x‖
  · intro m
    exact (strong_pow_limit hA hb m x).const_smul _
  · apply Eventually.of_forall
    intro n m
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, div_eq_mul_inv, mul_comm (‖z‖^m)]
    exact mul_le_mul_of_nonneg_left (pow_apply_bound (A n) (hb n) m x) (by positivity)

theorem strong_derivative_limit {A : α → H →L[ℂ] H} {B : H →L[ℂ] H} {l : Filter α}
    (hA : ∀ x, Tendsto (fun n => A n x) l (𝓝 (B x))) (hb : ∀ n, ‖A n‖ ≤ 1)
    (z : ℂ) (x : H) : Tendsto (fun n => (A n * exp (z • A n)) x) l (𝓝 ((B * exp (z • B)) x)) := by
  change Tendsto (fun n => A n (exp (z • A n) x)) l (𝓝 (B (exp (z • B) x)))
  exact apply_strong_limit (strong_exp_limit hA hb z x) hA hb

omit [CompleteSpace H] in
theorem apply_uniform_limit {A : α → H →L[ℂ] H} {B : H →L[ℂ] H} {l : Filter α}
    {u : α → H} {v : H} (hu : Tendsto u l (𝓝 v))
    (hA : ∀ x, Tendsto (fun n => A n x) l (𝓝 (B x))) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, ‖A n‖ ≤ K) : Tendsto (fun n => A n (u n)) l (𝓝 (B v)) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  have hk : 0 < K+1 := by linarith
  have h₁ := hu (ε/2/(K+1)) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp (hA v) (ε/2) (by positivity)
  filter_upwards [h₁, h₂] with n hn hn'
  have h₃ : dist (A n (u n)) (A n v) ≤ (K+1) * dist (u n) v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith [hb n]) (norm_nonneg _))
  have h₄ : (K+1) * dist (u n) v < ε/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hk).mp hn
  exact (dist_triangle _ (A n v) _).trans_lt (by linarith)

theorem exponential_norm_bound (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (z : ℂ) :
    ‖exp (z • A)‖ ≤ Real.exp ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  let f (m : ℕ) := ((m.factorial : ℂ)⁻¹ * z^m) • ((A^m) x)
  let b (m : ℕ) := (‖z‖^m / (m.factorial : ℝ)) * ‖x‖
  have hb : HasSum b (exp ‖z‖ * ‖x‖) := (NormedSpace.expSeries_div_hasSum_exp ‖z‖).mul_right ‖x‖
  have hbnd (m : ℕ) : ‖f m‖ ≤ b m := by
    dsimp only [f, b]
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, div_eq_mul_inv, mul_comm (‖z‖^m)]
    exact mul_le_mul_of_nonneg_left (pow_apply_bound A hA m x) (by positivity)
  have hf : Summable (fun m => ‖f m‖) := hb.summable.of_nonneg_of_le (fun m => norm_nonneg _) hbnd
  rw [exponential_apply_series]
  change ‖∑' m, f m‖ ≤ _
  exact (norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_le_tsum hbnd hb.summable).trans_eq (hb.tsum_eq.trans (by rw [Real.exp_eq_exp_ℝ])))

theorem derivative_norm_bound (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (z : ℂ) :
    ‖A * exp (z • A)‖ ≤ Real.exp ‖z‖ := by
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ 1 * ‖exp (z • A)‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact exponential_norm_bound A hA z

end Lattice.LayerSlope
