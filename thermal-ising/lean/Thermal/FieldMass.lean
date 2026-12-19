module

public import Thermal.Shells

/-!
# Quantitative growth of the damped first moment
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Thermal.Grid
namespace Thermal.FieldMass

variable {d : ℕ} [NeZero d] {q R : ℝ}

def coefficient (d : ℕ) (q : ℝ) := ((d:ℝ)+1)⁻¹ * ((d:ℝ)+1)^(-q)

theorem coefficient_pos (d : ℕ) (q : ℝ) : 0 < coefficient d q := by
  unfold coefficient
  positivity

omit [NeZero d] in
theorem damping_bound (r : 0 < R) {z : Site d} (u : rad z ≤ (d:ℝ)*R) :
    ((d:ℝ)+1)⁻¹ ≤ R / (R+rad z) := by
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) (by linarith [rad_nn z] : 0 < R + rad z)).mpr
  linarith

theorem power (hq : (d:ℝ)-1 < q) (hr : 1 ≤ R) :
    coefficient d q * R^((d:ℝ)-q) ≤ mass d q R := by
  let n := ⌊R⌋₊
  have r : 0 < R := zero_lt_one.trans_le hr
  have low : R ≤ (2*n+1:ℕ) := by
    push_cast
    have a : R < n + (1:ℝ) := Nat.lt_floor_add_one _
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have c := coefficient_pos d q
  have point (z) (hz : z ∈ cube d n) :
      coefficient d q * R^(-q) ≤ kernel q R z := by
    have w : (width z:ℝ) ≤ R :=
      (Nat.cast_le.mpr (cube_mem.mp hz)).trans (Nat.floor_le r.le)
    have h := (radius (shell_mem.mpr (rfl : width z = width z))).2.trans
      (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _))
    rw [coefficient,mul_assoc,← Real.mul_rpow (by positivity) r.le]
    have := rad_nn z
    exact mul_le_mul (damping_bound r h)
      (Real.rpow_le_rpow_of_nonpos (by linarith [rad_nn z]) (by linarith)
        (neg_nonpos.mpr (exponent_pos hq).le)) (by positivity) (by positivity)
  calc
    _ = R^d * (coefficient d q * R^(-q)) := by
      rw [sub_eq_add_neg,Real.rpow_add r,Real.rpow_natCast]
      ring
    _ ≤ ∑ _z ∈ cube d n, coefficient d q * R^(-q) := by
      rw [sum_const,nsmul_eq_mul,card_cube,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le low d) (by positivity)
    _ ≤ ∑ z ∈ cube d n, kernel q R z := sum_le_sum point
    _ ≤ _ := (kernel_sum hq r).sum_le_tsum _ (fun z _ => kernel_nonneg q r z)

theorem shell_lower {n : ℕ} (hn : 0 < n) (nr : (n:ℝ) ≤ R) :
    coefficient d d * (1 / (n:ℝ)) ≤ ∑ z ∈ shell d n, kernel d R z := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have r := p.trans_le nr
  have c := coefficient_pos d d
  have id : (n:ℝ)^d = (n:ℝ)^(d-1)*n := by
    rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos d)]
  calc
    _ = (n:ℝ)^(d-1) * (coefficient d d * (n:ℝ)^(-(d:ℝ))) := by
      rw [Real.rpow_neg p.le,Real.rpow_natCast,id]
      field_simp
    _ ≤ ∑ _z ∈ shell d n, coefficient d d * (n:ℝ)^(-(d:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (shell_count d hn).1
    _ ≤ _ := by
      refine sum_le_sum fun z hz => ?_
      have a := (radius hz).2
      have b := a.trans (mul_le_mul_of_nonneg_left nr (Nat.cast_nonneg _))
      rw [coefficient,mul_assoc,← Real.mul_rpow (by positivity) p.le]
      have o : (1:ℝ) ≤ n := by exact_mod_cast hn
      have := rad_nn z
      exact mul_le_mul (damping_bound r b)
        (Real.rpow_le_rpow_of_nonpos (by linarith [rad_nn z]) (by linarith)
          (by simp)) (by positivity) (by positivity)

theorem log_step (n : ℕ) :
    Real.log ((n+1:ℕ)+1:ℝ) - Real.log ((n:ℝ)+1) ≤ 1 / ((n:ℝ)+1) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  push_cast
  field_simp
  linarith

theorem log_floor (d : ℕ) [NeZero d] (r : 0 < R) :
    coefficient d d * Real.log R ≤ mass d d R := by
  let n := ⌊R⌋₊
  have c := coefficient_pos d d
  let S (i : ℕ) := shell d (i+1)
  have disjoint : (↑(range n) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun z u v =>
      ne (Nat.succ.inj ((shell_mem.mp u).symm.trans (shell_mem.mp v)))
  have hq : (d:ℝ)-1 < d := by linarith
  calc
    _ ≤ coefficient d d * Real.log ((n:ℝ)+1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log r (Nat.lt_floor_add_one R).le) c.le
    _ = ∑ i ∈ range n, coefficient d d *
        (Real.log ((i+1:ℕ)+1:ℝ) - Real.log ((i:ℝ)+1)) := by
      rw [← mul_sum,sum_range_sub (fun i : ℕ => Real.log ((i:ℝ)+1))]
      simp
    _ ≤ ∑ i ∈ range n, ∑ z ∈ S i, kernel d R z := by
      refine sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (log_step i) c.le).trans ?_
      have le : ((i+1:ℕ):ℝ) ≤ R :=
        (Nat.cast_le.mpr (show i+1 ≤ n from mem_range.mp hi)).trans (Nat.floor_le r.le)
      simpa only [Nat.cast_add,Nat.cast_one,S] using shell_lower (d := d) (n := i+1) (Nat.succ_pos i) le
    _ ≤ _ := by
      rw [← sum_biUnion disjoint]
      exact (kernel_sum hq r).sum_le_tsum _ (fun z _ => kernel_nonneg d r z)

/-- At the marginal power the logarithm comes from summing over
disjoint shells. A single macroscopic shell would give only a constant. -/
theorem logarithmic (d : ℕ) [NeZero d] (hr : 2 ≤ R) :
    coefficient d d / 2 * Real.log (2*R) ≤ mass d d R := by
  have r : 0 < R := by linarith
  apply le_trans _ (log_floor d r)
  rw [Real.log_mul (by norm_num) r.ne']
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
  nlinarith [mul_le_mul_of_nonneg_left h (coefficient_pos d d).le]

#print axioms power
#print axioms logarithmic

end Thermal.FieldMass
