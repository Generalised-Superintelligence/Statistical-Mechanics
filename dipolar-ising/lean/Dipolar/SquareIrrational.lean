module

public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# An irrational slope for the preferred edge length

Cartwright's integrals, as used in `Mathlib.Analysis.Real.Pi.Irrational`,
obey a recurrence in the square of the argument. A single differentiation
of the Wronskian on the half interval gives the recurrence and both initial
conditions. Clearing a denominator at each step avoids the need for
transcendence of π.
-/

@[expose] public section
noncomputable section
open Filter Real Set intervalIntegral
open scoped Nat
namespace Dipolar.SquareIrrational

private def t : ℝ := π / 2
private def moment (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, (1 - x^2)^n * cos (t * x)

private lemma base : t * moment 0 = 1 := by
  simp [moment, t]

private lemma recurrence (n : ℕ) :
    t^2 * moment (n+1) =
      2 * (n+1) * (2*n+1) * moment n - 4 * (n+1) * n * moment (n-1) := by
  let p (x : ℝ) := 1 - x^2
  let u (x : ℝ) := p x ^ (n+1)
  let v (x : ℝ) := -2 * (n+1) * x * p x ^ n
  let w (x : ℝ) := 4 * (n+1) * n * p x ^ (n-1) - 2 * (n+1) * (2*n+1) * p x ^ n
  let F (x : ℝ) := v x * cos (t*x) + t * u x * sin (t*x)
  have dp (x) : HasDerivAt p (-2*x) x := by
    convert (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have du (x) : HasDerivAt u (v x) x := by
    convert (dp x).pow (n+1) using 1
    simp only [v, Nat.cast_add_one, Nat.add_succ_sub_one]
    ring
  have dv (x) : HasDerivAt v (w x) x := by
    convert (hasDerivAt_const_mul (x := x) (-2*((n:ℝ)+1))).fun_mul ((dp x).fun_pow n) using 1
    dsimp only [w]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ (p x) n]
      push_cast
      unfold p
      ring
  have dF (x) : HasDerivAt F ((w x + t^2 * u x) * cos (t*x)) x := by
    have dt := hasDerivAt_const_mul (x := x) t
    convert ((dv x).fun_mul dt.cos).add (((du x).const_mul t).fun_mul dt.sin) using 1
    ring
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => dF x)
    (Continuous.intervalIntegrable (by unfold w u p; fun_prop) _ _)
  have h0 : F 0 = 0 := by simp [F, v]
  have h1 : F 1 = 0 := by simp [F, t, u, p]
  rw [h0,h1,sub_zero] at h
  simp only [w, u, p, add_mul _ (t^2 * _) (cos _), sub_mul _ _ (cos _),
    mul_assoc _ _ (cos _)] at h
  rw [integral_add, integral_sub] at h
  · simp only [integral_const_mul] at h
    unfold moment
    linarith
  all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma bounds (n : ℕ) : 0 < moment n ∧ moment n ≤ 1 := by
  have h (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      (1-x^2)^n * cos (t*x) ∈ Icc (0:ℝ) 1 := by
    have hp : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
    have hc : 0 ≤ cos (t*x) := by
      apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> unfold t <;>
        nlinarith [hx.1, hx.2, pi_pos]
    exact ⟨mul_nonneg (pow_nonneg hp _) hc,
      (mul_le_mul (pow_le_one₀ hp (by nlinarith) (n := n)) (cos_le_one _) hc zero_le_one).trans (by norm_num)⟩
  constructor
  · exact integral_pos zero_lt_one (by fun_prop) (fun x hx => (h x hx).1) ⟨0, by simp⟩
  · calc
      _ ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) :=
        integral_mono_on_of_le_Ioo (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const (fun x hx => (h x ⟨hx.1,hx.2.le⟩).2)
      _ = _ := by simp

private def scaled (b n : ℕ) : ℝ := ((b:ℝ)*t^2)^n / n ! * (t * moment n)

private lemma integral_scaled (a : ℤ) (b : ℕ) (h : (b:ℝ)*t^2 = a) (n : ℕ) :
    ∃ z : ℤ, scaled b n = z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp [scaled, base]⟩
  | one =>
    refine ⟨2*b, ?_⟩
    have e : t^2 * moment 1 = 2 * moment 0 := by simpa using recurrence 0
    simp [scaled]
    linear_combination (b:ℝ)*t*e + 2*b*base
  | more n ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    refine ⟨2*(2*(n:ℤ)+3)*b*j - 4*a*b*i, ?_⟩
    push_cast
    rw [← hi, ← hj, ← h]
    have e := recurrence (n+1)
    rw [Nat.add_sub_cancel] at e
    push_cast at e
    have hn : 0 < (n ! : ℝ) := by positivity
    unfold scaled
    rw [Nat.factorial_succ (n+1), Nat.factorial_succ n, pow_succ _ (n+1), pow_succ _ n]
    push_cast
    field_simp
    linear_combination (b:ℝ)^2*t^3*((b:ℝ)*t^2)^n * e

/-- The squared slope can be treated without assuming transcendence. -/
theorem pi_sq : Irrational (π^2) := by
  suffices Irrational (t^2) by
    apply Irrational.of_div_natCast 4
    convert this using 1
    unfold t
    push_cast
    ring
  rintro ⟨q,hq⟩
  have he : (q.den:ℝ) * t^2 = q.num := by
    rw [← hq, Rat.cast_def]
    exact mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)
  have ht : 0 < t := pi_div_two_pos
  have hb : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop ((q.den:ℝ) * t^2)).mul_const t
  rw [zero_mul] at lim
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const zero_lt_one).exists
  obtain ⟨z,hz⟩ := integral_scaled _ _ he n
  obtain ⟨hp,hu⟩ := bounds n
  have sz : 0 < (z:ℝ) ∧ (z:ℝ) < 1 := by
    rw [← hz, scaled, ← mul_assoc]
    exact ⟨by positivity, lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hu) hn⟩
  norm_cast at sz
  omega

theorem slope : Irrational (√3 / π) := by
  apply Irrational.of_pow 2
  rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  simpa using pi_sq.ratCast_div (by norm_num : (3:ℚ) ≠ 0)

end Dipolar.SquareIrrational
