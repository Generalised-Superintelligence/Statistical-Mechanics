module

public import Thermal.Annuli

/-!
# Critical lattice sums

The physical exponent is q + 1 with d - 1 < q ≤ d. The energy is
summable but the first moment diverges, including at equality.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Thermal.Grid
variable {d : ℕ}

def tail (q r : ℝ) : ℝ := r^(-q) / r
def coreWeight (q r : ℝ) : ℝ := (1+r)^(-q)
def kernel (q R : ℝ) (z : Site d) := (R / (R + rad z)) * coreWeight q (rad z)
def mass (d : ℕ) (q R : ℝ) := ∑' z : Site d, kernel q R z

variable [NeZero d]

lemma exponent_pos {q : ℝ} (hq : (d:ℝ)-1 < q) : 0 < q := by
  have p : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  linarith

lemma radial_sum {f : ℝ → ℝ} {C q : ℝ} (hq : (d:ℝ)-1 < q) (c : 0 ≤ C)
    (pos : ∀ r : ℝ, 0 ≤ r → 0 ≤ f r)
    (decay : ∀ r : ℝ, 1 ≤ r → f r ≤ C * tail q r) :
    Summable (fun z : Site d => f (rad z)) := by
  have p : 0 ≤ (fun z : Site d => f (rad z)) := fun z => pos _ (rad_nn z)
  rw [summable_partition p (@partition d)]
  refine ⟨fun n => (hasSum_fintype (β := shell d n) _).summable, ?_⟩
  have qp := exponent_pos hq
  have dp := NeZero.pos d
  have series := (Real.summable_nat_rpow.mpr
    (show ((d-1 : ℕ) : ℝ) + (-q) - 1 < -1 by rw [Nat.cast_sub dp, Nat.cast_one]; linarith)).mul_left
      ((d:ℝ) * 3^(d-1) * 2*C)
  apply series.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ng : (1:ℝ) ≤ n := by exact_mod_cast hn
  have npos : (0:ℝ) < n := by positivity
  rw [tsum_fintype, Real.norm_of_nonneg (sum_nonneg fun i _ => pos _ (rad_nn i.val))]
  calc
    _ ≤ ∑ _ : (shell d n), C * tail q n := by
      refine sum_le_sum fun i _ => ?_
      have a := (radius i.property).1
      have t := ng.trans a
      refine (decay _ t).trans (mul_le_mul_of_nonneg_left ?_ c)
      unfold tail
      exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_nonpos npos a (by linarith))
        npos a
    _ ≤ ((d:ℝ) * (3*n)^(d-1) * 2) * (C * tail q n) := by
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast (shell_count d hn).2
      · unfold tail
        positivity
    _ = _ := by
      rw [Real.rpow_sub_one npos.ne', Real.rpow_add npos, Real.rpow_natCast, tail, mul_pow]
      ring

omit [NeZero d] in
lemma kernel_nonneg {R : ℝ} (q : ℝ) (r : 0 < R) (z : Site d) : 0 ≤ kernel q R z := by
  have := rad_nn z
  unfold kernel coreWeight
  positivity

lemma kernel_sum {R q : ℝ} (hq : (d:ℝ)-1 < q) (r : 0 < R) : Summable (kernel (d := d) q R) := by
  have qp := exponent_pos hq
  apply radial_sum (f := fun x => R / (R+x) * coreWeight q x) hq r.le
  · intro x hx
    unfold coreWeight
    positivity
  intro x hx
  have xp : 0 < x := by linarith
  unfold coreWeight tail
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xp
    (show x ≤ 1+x by linarith) (by linarith)) r.le) xp (by linarith)

lemma infinite_weight {q : ℝ} (limit : q ≤ d) :
    ¬Summable (fun z : Site d => coreWeight q (rad z)) := by
  have p : 0 ≤ (fun z : Site d => coreWeight q (rad z)) := fun z =>
    Real.rpow_nonneg (by linarith [rad_nn z]) _
  rw [summable_partition p (@partition d)]
  rintro ⟨_,h⟩
  have step : Summable (fun n : ℕ => 1 / (n:ℝ)^1) := by
    apply (h.mul_left (((d:ℝ)+1)^d)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ng : (1:ℝ) ≤ n := by exact_mod_cast hn
    have np : (0:ℝ) < n := by positivity
    rw [Real.norm_of_nonneg (by positivity), tsum_fintype]
    calc
      _ = ((d:ℝ)+1)^d * (n:ℝ)^(d-1) * (1 / (((d:ℝ)+1)*n)^d) := by
        have id : (n:ℝ)^d = (n:ℝ)^(d-1)*n := by
          rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos d)]
        rw [mul_pow, id]
        field_simp
      _ ≤ ((d:ℝ)+1)^d * ∑ _ : (shell d n), 1 / (((d:ℝ)+1)*n)^d := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (shell_count d hn).1) (by positivity)) (by positivity)
      _ ≤ _ := by
        gcongr with z
        have hh := (radius z.property).2
        have nn := rad_nn z.val
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
        apply le_trans (Real.rpow_le_rpow_of_nonpos
          (show 0 < 1 + rad z.val by linarith) (by linarith) (by simp))
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact (lt_irrefl 1) (Real.summable_one_div_nat_pow.mp step)

theorem unbounded {q : ℝ} (hq : (d:ℝ)-1 < q) (limit : q ≤ d) :
    ∀ c : ℝ, ∃ R > 0, c < mass d q R := by
  intro c
  by_contra! h
  apply infinite_weight limit
  apply summable_of_sum_le (c := 2*c) (fun z => Real.rpow_nonneg (by linarith [rad_nn z]) _)
  intro s
  let R := 1 + ∑ z ∈ s, rad z
  have r : 0 < R := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun z _ => rad_nn z)
  calc
    _ ≤ ∑ z ∈ s, 2 * kernel q R z := by
      refine sum_le_sum fun z hz => ?_
      have t : rad z ≤ R := by
        unfold R
        linarith [(single_le_sum (f := rad) (fun u _ => rad_nn u) hz)]
      unfold kernel
      rw [← mul_assoc]
      have key : 1 ≤ 2 * (R / (R + rad z)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith [rad_nn z] : 0 < R + rad z)]
        linarith
      exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith [rad_nn z]) _) key
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (((kernel_sum hq r).sum_le_tsum s
        (fun z _ => kernel_nonneg q r z)).trans (h R r)) (by norm_num)

end Thermal.Grid
#print axioms Thermal.Grid.unbounded
