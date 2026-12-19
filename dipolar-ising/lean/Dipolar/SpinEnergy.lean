module

public import Dipolar.WallShift
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From spin correlations to the first-return comparison

The discounted probability of agreement with the current spin obeys a
one-step recursion. At the first change of sign, the two possible answers
are complementary. Integrating the recursion avoids counting pairs of
walls and also covers invariant components with no walls.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.WallShift

namespace Dipolar.SpinEnergy

variable {Ω : Type*} (T : Ω → Ω) (s : Ω → Bool) (q : ℝ)

def wall : Set Ω := {x | s x ≠ s (T x)}

def same (x : Ω) (n : ℕ) : ℝ := if s x = s (T^[n] x) then 1 else 0

def agreement (x : Ω) := (1 - q) * ∑' n : ℕ, q ^ n * same T s x n

def spin (x : Ω) : ℝ := if s x then 1 else -1

variable {T s q}

private theorem same_sum (p : 0 < q) (u : q < 1) (x : Ω) :
    Summable (fun n : ℕ => q ^ n * same T s x n) := by
  refine (summable_geometric_of_lt_one p.le u).of_norm_bounded fun n => ?_
  unfold same
  split <;> simp [Real.norm_eq_abs, abs_of_pos p, pow_nonneg p.le]

theorem agreement_bounds (p : 0 < q) (u : q < 1) (x : Ω) :
    0 ≤ agreement T s q x ∧ agreement T s q x ≤ 1 := by
  have pos := sub_pos.mpr u
  unfold agreement
  constructor
  · apply mul_nonneg pos.le
    exact tsum_nonneg fun n => mul_nonneg (pow_nonneg p.le n) (by unfold same; split <;> norm_num)
  · have a := (same_sum (T := T) (s := s) p u x).tsum_le_tsum (g := fun n => q ^ n)
      (fun n => by unfold same; split <;> simp [pow_nonneg p.le])
      (summable_geometric_of_lt_one p.le u)
    rw [tsum_geometric_of_lt_one p.le u] at a
    exact (mul_le_mul_of_nonneg_left a pos.le).trans_eq (mul_inv_cancel₀ pos.ne')

theorem spin_series (p : 0 < q) (u : q < 1) (x : Ω) :
    (∑' n : ℕ, q ^ n * (spin s x * spin s (T^[n] x) - 1)) =
      (2 / (1 - q)) * (agreement T s q x - 1) := by
  have e (n : ℕ) : q ^ n * (spin s x * spin s (T^[n] x) - 1) =
      2 * (q ^ n * same T s x n) - 2 * q ^ n := by
    unfold same spin
    cases s x <;> cases s (T^[n] x) <;> norm_num <;> ring
  simp_rw [e]
  rw [((same_sum p u x).mul_left 2).tsum_sub
    ((summable_geometric_of_lt_one p.le u).mul_left 2), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one p.le u, agreement]
  field_simp [sub_pos.mpr u]

theorem step (p : 0 < q) (u : q < 1) (x : Ω) [Decidable (x ∈ wall T s)] :
    agreement T s q x = 1 - q + q *
      (if x ∈ wall T s then 1 - agreement T s q (T x) else agreement T s q (T x)) := by
  unfold agreement
  rw [(same_sum p u x).tsum_eq_zero_add]
  have zero : same T s x 0 = 1 := by simp [same]
  rw [zero, pow_zero, one_mul]
  split
  · rename_i h
    have e (n : ℕ) : q ^ (n+1) * same T s x (n+1) =
        q * (q ^ n - q ^ n * same T s (T x) n) := by
      change s x ≠ s (T x) at h
      unfold same
      rw [iterate_succ_apply, pow_succ]
      cases a : s x <;> cases b : s (T x) <;> cases c : s (T^[n] (T x)) <;>
        simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false,
          not_false_eq_true, ite_true, ite_false] <;> ring
    simp_rw [e]
    rw [tsum_mul_left, (summable_geometric_of_lt_one p.le u).tsum_sub (same_sum p u (T x)),
      tsum_geometric_of_lt_one p.le u]
    field_simp [sub_pos.mpr u]
  · rename_i h
    have eq : s x = s (T x) := not_ne_iff.mp h
    have e (n : ℕ) : q ^ (n+1) * same T s x (n+1) =
        q * (q ^ n * same T s (T x) n) := by
      unfold same
      rw [iterate_succ_apply, eq, pow_succ']
      ring
    simp_rw [e]
    rw [tsum_mul_left]
    ring

theorem on_piece {x : Ω} {n : ℕ} (p : 0 < q) (u : q < 1)
    (h : x ∈ returnPiece T (wall T s) n) :
    agreement T s q (T x) = 1 - q ^ returnTime T (wall T s) x *
      agreement T s q (T (nextWall T (wall T s) x)) := by
  classical
  have eq (k : ℕ) (hk : k ≤ n) :
      1 - agreement T s q (T x) = q ^ k * (1 - agreement T s q (T^[k+1] x)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := step (T := T) (s := s) p u (T^[k+1] x)
      rw [ite_eq_right (h.2.2 k hk)] at e
      rw [ih (by omega), pow_succ, iterate_succ_apply' T (k+1), e]
      ring
  have e := step (T := T) (s := s) p u (T^[n+1] x)
  rw [ite_eq_left h.2.1] at e
  rw [nextWall_on_piece h, returnTime_on_piece h, pow_succ]
  have a := eq n le_rfl
  rw [e] at a
  linarith

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem measurable_agreement (ht : Measurable T) (hs : Measurable s) (q : ℝ) :
    Measurable (agreement T s q) := by
  unfold agreement
  refine measurable_const.mul (Measurable.tsum fun n => measurable_const.mul ?_)
  exact measurable_const.piecewise (measurableSet_eq_fun hs (hs.comp (ht.iterate n)))
    measurable_const

/-- The original spin-pair series is a wall integral. There is no division
by the wall density, which can vanish. -/
theorem wall_identity (pres : MeasurePreserving T μ μ) (emb : MeasurableEmbedding T)
    (hs : Measurable s) (p : 0 < q) (u : q < 1) :
    (∫ x, ∑' n : ℕ, q ^ n * (spin s x * spin s (T^[n] x) - 1) ∂μ) =
      (-2 * q / (1 - q)^2) * ∫ x in wall T s, (2 * agreement T s q (T x) - 1) ∂μ := by
  classical
  let z := agreement T s q
  have hw : MeasurableSet (wall T s) := (measurableSet_eq_fun hs (hs.comp pres.measurable)).compl
  have mz : Measurable z := measurable_agreement pres.measurable hs q
  have iz : Integrable z μ := by
    refine (integrable_const (1:ℝ)).mono' mz.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    obtain ⟨lo,hi⟩ := agreement_bounds (T := T) (s := s) p u x
    rwa [Real.norm_eq_abs, abs_of_nonneg lo]
  have it : Integrable (fun x => z (T x)) μ := by
    apply (integrable_map_measure mz.aestronglyMeasurable pres.measurable.aemeasurable).mp
    rwa [pres.map_eq]
  let g := fun x => 2 * z (T x) - 1
  have ig : Integrable g μ := (it.const_mul 2).sub (integrable_const 1)
  have point (x : Ω) : z x - 1 =
      q * ((z (T x) - 1) - (wall T s).indicator g x) := by
    have e := step (T := T) (s := s) p u x
    by_cases h : x ∈ wall T s <;> simp only [indicator, h, ite_true, ite_false, g, z, e] <;> ring
  have eq := integral_congr_ae (μ := μ) (Eventually.of_forall point)
  have it1 : Integrable (fun x => z (T x) - 1) μ := it.sub (integrable_const 1)
  rw [integral_const_mul, integral_sub it1 (ig.indicator hw),
    integral_indicator hw, pres.integral_comp emb (fun y => z y - 1)] at eq
  simp_rw [spin_series p u]
  rw [integral_const_mul]
  change 2 / (1-q) * (∫ x, z x - 1 ∂μ) = -2*q/(1-q)^2 * ∫ x in wall T s, g x ∂μ
  field_simp [sub_pos.mpr u]
  linarith

/-- The equality case now refers to the spin process itself. -/
theorem spin_run_rigidity (pres : MeasurePreserving T μ μ) (emb : MeasurableEmbedding T)
    (hs : Measurable s) (p : 0 < q) (u : q < 1) :
    let h := returnTime T (wall T s)
    let τ := nextWall T (wall T s)
    let loss := ∫ x in wall T s, (1 / (1 + q ^ h x) - agreement T s q (T x)) ∂μ
    0 ≤ loss ∧ (loss = 0 ↔ ∀ᵐ x ∂μ.restrict (wall T s), ∀ n : ℕ, h ((τ^[n]) x) = h x) := by
  have hw : MeasurableSet (wall T s) := (measurableSet_eq_fun hs (hs.comp pres.measurable)).compl
  have pos := returnTime_pos_ae pres hw
  refine Dipolar.LineRigidity.stationary_exponential_run_comparison
    (nextWall_measurePreserving pres emb hw) _ _ p u
    (measurable_returnTime pres.measurable hw)
    ((measurable_agreement pres.measurable hs q).comp pres.measurable)
    pos (Eventually.of_forall fun x => agreement_bounds p u _) ?_
  filter_upwards [pos] with x hx
  classical
  by_cases h : ∃ k, x ∈ returnPiece T (wall T s) k
  · exact on_piece p u h.choose_spec
  · simp [returnTime, h] at hx

/-- Sharp comparison with the equal-run reference energy for a single
exponential interaction. The integral on the left is over the unnormalized
wall measure. This formulation permits a component with no walls. -/
theorem sharp_spin_bound (pres : MeasurePreserving T μ μ) (emb : MeasurableEmbedding T)
    (hs : Measurable s) (p : 0 < q) (u : q < 1) :
    let h := returnTime T (wall T s)
    let τ := nextWall T (wall T s)
    let ref := (-2*q/(1-q)^2) * ∫ x in wall T s, (2 * (1 / (1 + q ^ h x)) - 1) ∂μ
    let E := ∫ x, ∑' n : ℕ, q ^ n * (spin s x * spin s (T^[n] x) - 1) ∂μ
    ref ≤ E ∧ (ref = E ↔ ∀ᵐ x ∂μ.restrict (wall T s), ∀ n : ℕ, h ((τ^[n]) x) = h x) := by
  intro h τ ref E
  let ν := μ.restrict (wall T s)
  let a := fun x => 1 / (1 + q ^ h x)
  let b := fun x => agreement T s q (T x)
  have hw : MeasurableSet (wall T s) := (measurableSet_eq_fun hs (hs.comp pres.measurable)).compl
  have mh : Measurable h := measurable_returnTime pres.measurable hw
  have ma : Measurable a := by unfold a; fun_prop
  have ia : Integrable a ν := by
    refine (integrable_const (1:ℝ)).mono' ma.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    unfold a
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (by have := pow_nonneg p.le (h x); linarith)
  have mb : Measurable b := (measurable_agreement pres.measurable hs q).comp pres.measurable
  have ib : Integrable b ν := by
    refine (integrable_const (1:ℝ)).mono' mb.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    obtain ⟨lo,hi⟩ := agreement_bounds (T := T) (s := s) p u (T x)
    unfold b
    rwa [Real.norm_eq_abs, abs_of_nonneg lo]
  let loss := ∫ x, (a x - b x) ∂ν
  have rigid : 0 ≤ loss ∧ (loss = 0 ↔ ∀ᵐ x ∂ν, ∀ n : ℕ, h ((τ^[n]) x) = h x) :=
    spin_run_rigidity pres emb hs p u
  have diff : E - ref = (4*q/(1-q)^2) * loss := by
    unfold E
    rw [wall_identity pres emb hs p u]
    change -2*q/(1-q)^2 * (∫ x, (2*b x - 1) ∂ν) -
      -2*q/(1-q)^2 * (∫ x, (2*a x - 1) ∂ν) = (4*q/(1-q)^2) * (∫ x, (a x - b x) ∂ν)
    rw [integral_sub (ib.const_mul 2) (integrable_const 1),
      integral_sub (ia.const_mul 2) (integrable_const 1), integral_sub ia ib,
      integral_const_mul, integral_const_mul]
    ring
  have pos : 0 < 4*q/(1-q)^2 := by have := sub_pos.mpr u; positivity
  constructor
  · exact sub_nonneg.mp (diff.symm ▸ mul_nonneg pos.le rigid.1)
  · rw [eq_comm, ← sub_eq_zero, diff, mul_eq_zero, or_iff_right pos.ne']
    exact rigid.2

end Dipolar.SpinEnergy
