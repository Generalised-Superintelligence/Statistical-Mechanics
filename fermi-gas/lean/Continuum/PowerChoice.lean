module

public import Continuum.Rates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Recovering a uniform power saving from a two-scale test
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
open Continuum.Rates (Scale Order Poly Rapid)
namespace Continuum.PowerChoice

variable {I : Type*} {r w : I → ℝ} {P : I → ℝ → Prop} {C m : ℝ}

def Test (r w : I → ℝ) (P : I → ℝ → Prop) : Prop :=
  ∀ (b : Scale) (i : ℕ → I), Rapid b (fun n => (r (i n))⁻¹) →
    Poly b (fun n => w (i n)) → ∃ e : ℕ → ℝ, Rapid b e ∧ ∀ᶠ n in atTop, P (i n) (e n)

def degree (n : ℕ) := (n:ℝ)+2

theorem degree_two (n : ℕ) : 2 ≤ degree n := le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem degree_pos (n : ℕ) : 0 < degree n := by unfold degree; positivity

theorem degree_limit : Tendsto degree atTop atTop :=
  tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop

theorem rapid {b : Scale} {a : ℕ → ℝ} (h : ∀ n, 0 < a n)
    (e : ∀ n, b n = a n ^ (degree n)⁻¹) :
    Rapid b (fun n => (a n)⁻¹) := by
  intro s
  filter_upwards [degree_limit.eventually (eventually_ge_atTop (-s))] with n k
  rw [Real.norm_of_nonneg (inv_pos.mpr (h n)).le]
  have t : b n ^ (-degree n) = (a n)⁻¹ := by
    rw [e,← Real.rpow_mul (h _).le,mul_neg,inv_mul_cancel₀ (degree_pos n).ne',Real.rpow_neg_one]
  rw [← t]
  exact Real.rpow_le_rpow_of_exponent_le (b.one n) (neg_le.mp k)

theorem uniform (hr : ∀ x, 1 ≤ r x) (hw : ∀ x, 1 ≤ w x) (p : 1 ≤ C) (d : 0 ≤ m)
    (mono : ∀ x, Monotone (P x)) (coarse : ∀ x, P x (C*w x^m)) (a : Test r w P) :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧ ∀ x, P x (A * r x^(-k) * w x^(m+1)) := by
  by_contra! fail
  have c := zero_lt_one.trans_le p
  have f (n : ℕ) := fail (degree n)⁻¹ (degree n*C)
    (inv_pos.mpr (degree_pos n)) (mul_pos (degree_pos n) c).le
  choose i bad using f
  let g (n : ℕ) := r (i n) ^ (degree n)⁻¹
  have v (n : ℕ) : 0 < w (i n) := zero_lt_one.trans_le (hw _)
  have u (n : ℕ) : 0 < r (i n) := zero_lt_one.trans_le (hr _)
  have l (n : ℕ) : 0 < g n := Real.rpow_pos_of_pos (u n) _
  have t (n : ℕ) : degree n*w (i n) < g n := by
    have j := lt_of_not_ge (fun h => bad n (mono _ h (coarse _)))
    rw [Real.rpow_neg (u _).le, Real.rpow_add_one (v n).ne'] at j
    change degree n*C*(g n)⁻¹*(w (i n)^m*w (i n)) < _ at j
    have y := Real.rpow_pos_of_pos (v n) m
    have o := l n
    field_simp at j
    exact j
  have x (n : ℕ) : degree n ≤ g n :=
    (le_mul_of_one_le_right (degree_pos n).le (hw _)).trans (t n).le
  let b : Scale := ⟨g,fun n => (degree_two n).trans (x n),
    tendsto_atTop_mono x degree_limit⟩
  have h : Poly b (fun n => w (i n)) := by
    refine (Poly.self b).le (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (v n).le,Real.norm_of_nonneg (b.pos _).le]
    exact (le_mul_of_one_le_left (v n).le (one_le_two.trans (degree_two _))).trans (t n).le
  obtain ⟨e,j,k⟩ := a b i (rapid u (fun _ => rfl)) h
  obtain ⟨n,y,z⟩ := (k.and (j (-1))).exists
  apply bad n
  refine mono _ ((le_abs_self _).trans (z.trans ?_)) y
  rw [Real.rpow_neg_one,Real.rpow_neg (u n).le]
  change (g n)⁻¹ ≤ degree n*C*(g n)⁻¹*w (i n)^(m+1)
  have q := one_le_mul_of_one_le_of_one_le (one_le_two.trans (degree_two n)) p
  exact (le_mul_of_one_le_left (inv_pos.mpr (l n)).le q).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans q) (inv_pos.mpr (l n)).le)
      (Real.one_le_rpow (hw _) (by linarith)))

end Continuum.PowerChoice
