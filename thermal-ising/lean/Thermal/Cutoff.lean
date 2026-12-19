module

public import Thermal.Coexist
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of the pressure crossings over contour cutoffs

A pressure crossing in the strip around the previous cutoff can be chosen
recursively. Summable displacement bounds keep the roots inside the range
where the strip hypotheses are available and bound the error after any cutoff.

The restricted pressures, their derivative bounds, and the comparison of
consecutive pressures are analytic inputs.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Thermal.Cutoff

/-- The hypotheses needed to tune one more contour cutoff at a root in the
allowed range. At step n, the current pressure difference is P (n + 1). -/
structure StripData (P derivative : ℕ → ℝ → ℝ)
    (radius error : ℕ → ℝ) (minSlope maxSlope bound : ℝ) : Prop where
  positiveSlope : 0 < minSlope
  positiveRadius : ∀ n, 0 < radius n
  displacementFits : ∀ n, error n < radius n
  continuousPressure : ∀ n center, |center| ≤ bound → P n center = 0 →
    ContinuousOn (P (n + 1)) (Icc (center - radius n) (center + radius n))
  hasDerivative : ∀ n center, |center| ≤ bound → P n center = 0 →
    ∀ t ∈ Ioo (center - radius n) (center + radius n),
      HasDerivAt (P (n + 1)) (derivative (n + 1) t) t
  slopeLower : ∀ n center, |center| ≤ bound → P n center = 0 →
    ∀ t ∈ Ioo (center - radius n) (center + radius n), minSlope ≤ derivative (n + 1) t
  slopeUpper : ∀ n center, |center| ≤ bound → P n center = 0 →
    ∀ t ∈ Ioo (center - radius n) (center + radius n), derivative (n + 1) t ≤ maxSlope
  mismatch : ∀ n center, |center| ≤ bound → P n center = 0 →
    |P (n + 1) center| ≤ minSlope * error n

set_option maxHeartbeats 500000 in
/-- Starting at a specified cutoff-zero root, all cutoff roots exist. They
remain in the range of the strip estimates, and the limit has a tail-sum
error bound at every cutoff. -/
theorem tune_and_converge {P derivative : ℕ → ℝ → ℝ} {radius error : ℕ → ℝ}
    {minSlope maxSlope bound initial : ℝ}
    (strip : StripData P derivative radius error minSlope maxSlope bound)
    (initialRoot : P 0 initial = 0) (errorNonnegative : ∀ n, 0 ≤ error n)
    (summable : Summable error) (room : |initial| + ∑' n, error n ≤ bound) :
    ∃ (roots : ℕ → ℝ) (limit : ℝ),
      roots 0 = initial ∧
      (∀ n, P n (roots n) = 0) ∧
      (∀ n, |roots n| ≤ bound) ∧
      (∀ n, |roots (n + 1) - roots n| ≤ error n) ∧
      (∀ n v, v ∈ Icc (roots n - radius n) (roots n + radius n) →
        P (n + 1) v = 0 → v = roots (n + 1)) ∧
      Tendsto roots atTop (𝓝 limit) ∧
      (∀ n, |limit - roots n| ≤ ∑' k, error (n + k)) := by
  let spent (n : ℕ) := ∑ k ∈ Finset.range n, error k
  let RootAt (n : ℕ) := {z : ℝ // P n z = 0 ∧ |z - initial| ≤ spent n}
  have confined (n : ℕ) (root : RootAt n) : |root.1| ≤ bound := by
    calc
      |root.1| = |(root.1 - initial) + initial| := by rw [sub_add_cancel]
      _ ≤ |root.1 - initial| + |initial| := abs_add_le _ _
      _ ≤ spent n + |initial| := add_le_add root.2.2 le_rfl
      _ ≤ bound := by
        have h : spent n ≤ ∑' k, error k :=
          summable.sum_le_tsum _ (fun k _ => errorNonnegative k)
        linarith
  have next (n : ℕ) (root : RootAt n) :
      ∃ w : RootAt (n + 1), |w.1 - root.1| ≤ error n ∧
        ∀ v ∈ Icc (root.1 - radius n) (root.1 + radius n), P (n + 1) v = 0 → v = w.1 := by
    have hbound := confined n root
    have hzero := root.2.1
    obtain ⟨w, _, hz, hdist, hunique⟩ := Thermal.Coexist.crossing_in_strip
      (strip.positiveRadius n) strip.positiveSlope
      (strip.continuousPressure n root.1 hbound hzero)
      (strip.hasDerivative n root.1 hbound hzero)
      (strip.slopeLower n root.1 hbound hzero)
      (strip.slopeUpper n root.1 hbound hzero)
      (strip.mismatch n root.1 hbound hzero)
      (mul_lt_mul_of_pos_left (strip.displacementFits n) strip.positiveSlope)
    have hstep : |w - root.1| ≤ error n := by
      rwa [mul_comm minSlope (error n), mul_div_cancel_right₀ _ strip.positiveSlope.ne'] at hdist
    have hpref : |w - initial| ≤ spent (n + 1) := by
      rw [show w - initial = (w - root.1) + (root.1 - initial) by ring]
      calc
        _ ≤ |w - root.1| + |root.1 - initial| := abs_add_le _ _
        _ ≤ error n + spent n := add_le_add hstep root.2.2
        _ = spent (n + 1) := by simp [spent, sum_range_succ, add_comm]
    exact ⟨⟨w, hz, hpref⟩, hstep, hunique⟩
  let base : RootAt 0 := ⟨initial, initialRoot, by simp [spent]⟩
  let chain : (n : ℕ) → RootAt n := Nat.rec base (fun n root => (next n root).choose)
  let roots (n : ℕ) : ℝ := (chain n).1
  have hstep (n : ℕ) : |roots (n + 1) - roots n| ≤ error n :=
    (next n (chain n)).choose_spec.1
  have distance (n : ℕ) : dist (roots n) (roots n.succ) ≤ error n := by
    rw [Real.dist_eq, abs_sub_comm (roots n) (roots n.succ)]
    exact hstep n
  obtain ⟨limit, limitProof⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable error distance summable)
  refine ⟨roots, limit, rfl, fun n => (chain n).2.1, fun n => confined n (chain n),
    hstep, ?_, limitProof, ?_⟩
  · intro n
    exact (next n (chain n)).choose_spec.2
  · intro n
    have h := dist_le_tsum_of_dist_le_of_tendsto error distance summable limitProof n
    rw [Real.dist_eq, abs_sub_comm (roots n) limit] at h
    exact h

/-- Two sequences starting at the same root and staying inside the chosen
strips agree if the next crossing is unique in every strip. -/
theorem roots_unique {P : ℕ → ℝ → ℝ} {radius roots other : ℕ → ℝ}
    (sameStart : other 0 = roots 0)
    (unique : ∀ n v, v ∈ Icc (roots n - radius n) (roots n + radius n) →
      P (n + 1) v = 0 → v = roots (n + 1))
    (otherRoot : ∀ n, P n (other n) = 0)
    (otherInStrip : ∀ n,
      other (n + 1) ∈ Icc (other n - radius n) (other n + radius n)) :
    other = roots := by
  funext n
  induction n with
  | zero => exact sameStart
  | succ n ih =>
      apply unique n (other (n + 1)) _ (otherRoot (n + 1))
      simpa only [ih] using otherInStrip n

/-- A leading term computed at a fixed cutoff transfers to the limit by
adding the tail of the displacement series to its error. -/
theorem transfer_error {roots error : ℕ → ℝ} {limit prediction finiteError : ℝ}
    (distance : ∀ n, |roots (n + 1) - roots n| ≤ error n)
    (summable : Summable error) (converges : Tendsto roots atTop (𝓝 limit))
    (n : ℕ) (finiteBound : |roots n - prediction| ≤ finiteError) :
    |limit - prediction| ≤ finiteError + ∑' k, error (n + k) := by
  have step (n : ℕ) : dist (roots n) (roots n.succ) ≤ error n := by
    simpa [Real.dist_eq, abs_sub_comm] using distance n
  have tail : |limit - roots n| ≤ ∑' k, error (n + k) := by
    simpa [Real.dist_eq, abs_sub_comm] using
      dist_le_tsum_of_dist_le_of_tendsto error step summable converges n
  rw [show limit - prediction = (limit - roots n) + (roots n - prediction) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- The square-root exponential in the contour-area estimate is summable.
The fourth Taylor term of the exponential gives a comparison to n⁻². -/
theorem summable_sqrt_exponential {a : ℝ} (positive : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-(a * Real.sqrt n))) := by
  apply (summable_nat_add_iff 1).mp
  have power : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have shifted : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr power
  apply (shifted.mul_left (24 / a ^ 4)).of_nonneg_of_le (fun n => (Real.exp_pos _).le)
  intro n
  let t : ℝ := (n + 1 : ℕ)
  have tp : 0 < t := by dsimp [t]; positivity
  change Real.exp (-(a * Real.sqrt t)) ≤ (24 / a ^ 4) * (t ^ 2)⁻¹
  have power4 : (Real.sqrt t) ^ 4 = t ^ 2 := by
    rw [show (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 by ring, Real.sq_sqrt tp.le]
  have h := Real.pow_div_factorial_le_exp (a * Real.sqrt t)
    (mul_nonneg positive.le (Real.sqrt_nonneg t)) 4
  norm_num at h
  rw [mul_pow, power4] at h
  rw [Real.exp_neg]
  calc
    _ ≤ (a ^ 4 * t ^ 2 / 24)⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by field_simp

/-- For β at least one, the cutoff tail retains a stretched-exponential
factor at the first omitted scale, with a prefactor independent of β. -/
theorem sqrt_exponential_tail {a β : ℝ} (positive : 0 < a) (large : 1 ≤ β) (n : ℕ) :
    (∑' k : ℕ, Real.exp (-(a * β * Real.sqrt (n + k : ℕ)))) ≤
      Real.exp (-(a * β / 2 * Real.sqrt n)) *
        ∑' k : ℕ, Real.exp (-(a / 2 * Real.sqrt k)) := by
  have betaPositive : 0 < β := zero_lt_one.trans_le large
  have coeffHalf : 0 < a / 2 := by positivity
  have hleft : Summable (fun k : ℕ => Real.exp (-(a * β * Real.sqrt (n + k : ℕ)))) :=
    (summable_sqrt_exponential (mul_pos positive betaPositive)).comp_injective
      (add_right_injective n)
  have hright : Summable (fun k : ℕ =>
      Real.exp (-(a * β / 2 * Real.sqrt n)) * Real.exp (-(a / 2 * Real.sqrt k))) :=
    (summable_sqrt_exponential coeffHalf).mul_left _
  rw [← tsum_mul_left]
  apply hleft.tsum_le_tsum _ hright
  intro k
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn : Real.sqrt n ≤ Real.sqrt (n + k : ℕ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ n + k by omega))
  have hk : Real.sqrt k ≤ Real.sqrt (n + k : ℕ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show k ≤ n + k by omega))
  have first := mul_le_mul_of_nonneg_left hn (show 0 ≤ a * β / 2 by positivity)
  have coeff : a / 2 ≤ a * β / 2 := by
    have := mul_le_mul_of_nonneg_left large positive.le
    linarith
  have second :=
    (mul_le_mul_of_nonneg_left hk coeffHalf.le).trans
      (mul_le_mul_of_nonneg_right coeff (Real.sqrt_nonneg (n + k : ℕ)))
  linarith

/-- If the chosen area cutoff has a large enough square root, the limiting
root inherits any finite-cutoff estimate with an exponentially small error
at the specified energy. -/
theorem freeze_cutoff {roots : ℕ → ℝ} {limit a β C prediction finiteError targetEnergy : ℝ}
    (positive : 0 < a) (large : 1 ≤ β) (constant : 0 ≤ C)
    (step : ∀ n, |roots (n + 1) - roots n| ≤ C * Real.exp (-(a * β * Real.sqrt (n + 1 : ℕ))))
    (converges : Tendsto roots atTop (𝓝 limit))
    (n : ℕ) (enough : targetEnergy ≤ a * Real.sqrt (n + 1 : ℕ) / 2)
    (finiteBound : |roots n - prediction| ≤ finiteError) :
    |limit - prediction| ≤ finiteError +
      C * (∑' k : ℕ, Real.exp (-(a / 2 * Real.sqrt k))) * Real.exp (-(β * targetEnergy)) := by
  have betaPositive : 0 < β := zero_lt_one.trans_le large
  have summable : Summable (fun n : ℕ => C * Real.exp (-(a * β * Real.sqrt (n + 1 : ℕ)))) :=
    ((summable_nat_add_iff 1).mpr
      (summable_sqrt_exponential (mul_pos positive betaPositive))).mul_left _
  have tail := transfer_error step summable converges n finiteBound
  have index (k : ℕ) : n + k + 1 = n + 1 + k := by omega
  simp_rw [index, tsum_mul_left] at tail
  have exp_bound : Real.exp (-(a * β / 2 * Real.sqrt (n + 1 : ℕ))) ≤
      Real.exp (-(β * targetEnergy)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left enough betaPositive.le
    nlinarith
  have summableConst :
      0 ≤ ∑' k : ℕ, Real.exp (-(a / 2 * Real.sqrt k)) := tsum_nonneg fun _ => (Real.exp_pos _).le
  calc
    _ ≤ finiteError + C * ∑' k : ℕ, Real.exp (-(a * β * Real.sqrt (n + 1 + k : ℕ))) := tail
    _ ≤ finiteError + C * (Real.exp (-(a * β / 2 * Real.sqrt (n + 1 : ℕ))) *
        ∑' k : ℕ, Real.exp (-(a / 2 * Real.sqrt k))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (sqrt_exponential_tail positive large (n + 1)) constant)
    _ ≤ _ := by
      rw [mul_comm (Real.exp _) (∑' k : ℕ, Real.exp (-(a / 2 * Real.sqrt k))), ← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left exp_bound (mul_nonneg constant summableConst))

end Thermal.Cutoff

#print axioms Thermal.Cutoff.tune_and_converge
#print axioms Thermal.Cutoff.roots_unique
#print axioms Thermal.Cutoff.transfer_error
#print axioms Thermal.Cutoff.sqrt_exponential_tail
#print axioms Thermal.Cutoff.freeze_cutoff
