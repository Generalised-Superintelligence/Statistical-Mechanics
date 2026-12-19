module

public import Continuum.Overlap

/-!
# Comparing a short chord displacement with a step of arbitrary length

Subdivide the comparison length t into n steps. At most floor(ns/t)
steps fit into distance s. The unfilled piece has vanishing weight.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open Continuum.Dilation Continuum.Overlap
namespace Continuum.Subdivision

theorem rational_limit {x A B : ℝ} (px : 0 ≤ x) (pa : 0 ≤ A)
    (bound : ∀ n : ℕ, 0 < n → ∀ k : ℕ, (k:ℝ) ≤ x*n → k*A ≤ n*B) :
    x*A ≤ B := by
  by_contra! big
  obtain ⟨n,h⟩ := exists_nat_gt (A / (x*A-B))
  have den := sub_pos.mpr big
  have p : 0 < n := by
    exact_mod_cast (div_nonneg pa den.le).trans_lt h
  have e := (div_lt_iff₀ den).mp h
  have f := bound n p _ (Nat.floor_le (by positivity : 0 ≤ x*n))
  have g := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (x*n)).le pa
  linarith only [e,f,g]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} {v c : E} {s t b δ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem upper_steps (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (v : E) (p : 0 < δ) (n : ℕ) :
    loss μ S ((n*δ) • v) ≤ n * loss μ S (δ • v) := by
  induction n with
  | zero => simp [loss,leave]
  | succ n ih =>
    have inc := increment cv op fin v (show 0 ≤ n*δ by positivity) p
    have le := Translates.monotone (convex_stay cv ((n*δ) • v))
      (open_stay op _).measurableSet cv op.measurableSet fin inter_subset_left (δ • v)
    rw [Nat.cast_succ,add_mul,one_mul,inc,add_mul,one_mul]
    exact add_le_add ih le

theorem lower_steps (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c+b • v ∈ S) (ps : 0 < s) (lt : s < b)
    (p : 0 < δ) (k : ℕ) (fits : k*δ ≤ s) :
    k * ((1-s/b)^Module.finrank ℝ E * loss μ S (δ • v)) ≤ loss μ S ((k*δ) • v) := by
  induction k with
  | zero => simp [loss,leave]
  | succ k ih =>
    have pb := ps.trans lt
    have a : 0 < 1-s/b := sub_pos.mpr ((div_lt_one pb).mpr lt)
    have pk : 0 ≤ k*δ := by positivity
    have fk : k*δ ≤ s := by push_cast at fits; linarith only [p,fits]
    have incl := inside cv hc hv ps lt pk fk
    have e := lower μ a (sub_le_self _ (by positivity)) cv fin c (δ • v)
    have f : μ (stay S ((k*δ) • v)) < ⊤ := (measure_mono inter_subset_left).trans_lt fin
    have le := Translates.monotone (convex cv c (1-s/b)) (opened op c a).measurableSet
      (convex_stay cv _) (open_stay op _).measurableSet f incl (δ • v)
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,increment cv op fin v pk p]
    exact add_le_add (ih fk) (e.trans le)

theorem compare (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c+b • v ∈ S) (ps : 0 < s) (lt : s < b) (pt : 0 < t) :
    (1-s/b)^Module.finrank ℝ E * s * (loss μ S (t • v) / t) ≤ loss μ S (s • v) := by
  let a := (1-s/b)^Module.finrank ℝ E
  have pa : 0 < a := pow_pos (sub_pos.mpr ((div_lt_one (ps.trans lt)).mpr lt)) _
  rw [show (1-s/b)^Module.finrank ℝ E * s * (loss μ S (t • v) / t) =
    (s/t) * (a * loss μ S (t • v)) by unfold a; ring]
  apply rational_limit (by positivity) (mul_nonneg pa.le measureReal_nonneg)
  intro n pn k pk
  have rn : 0 < (n:ℝ) := by exact_mod_cast pn
  have dt : 0 < t/n := by positivity
  have fits : (k:ℝ) * (t/n) ≤ s := by
    calc
      _ ≤ s/t*n * (t/n) := mul_le_mul_of_nonneg_right pk dt.le
      _ = s := by field_simp
  have u := upper_steps cv op fin v dt n
  rw [mul_div_cancel₀ _ rn.ne'] at u
  have l := (lower_steps cv op fin hc hv ps lt dt k fits).trans
    (ray_mono cv fin v ps (by positivity) fits)
  calc
    _ ≤ k * (a * (n * loss μ S ((t/n) • v))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u pa.le) (by positivity)
    _ = n * (k * (a * loss μ S ((t/n) • v))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l rn.le

end Continuum.Subdivision
