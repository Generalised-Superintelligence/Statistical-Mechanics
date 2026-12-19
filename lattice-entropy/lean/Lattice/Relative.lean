module

public import Lattice.Sandwich
public import Lattice.Cooling

/-!
# Uniform shift comparison for the variance of a convex cut

The comparison applies to every bounded measurable occupation, without
assumptions on the curvature or smoothness of the Fermi surface. At
positive temperature the observable is the variance less the bulk
variance of the actual number of sampled sites.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface Lattice.Sandwich
namespace Lattice.Relative

variable {d : Type*} [Fintype d] {S : Set (d → ℝ)} {θ c : d → ℝ}
    {A : Finset (d → ℤ)} {u : ℝ}

theorem loss_sum (fin : volume S < ⊤) {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    Summable fun h => weight (coeff a) h * volumeLoss S h := by
  refine ((parseval ha).summable.mul_right (volume S).toReal).of_norm_bounded fun h => ?_
  have p : 0 ≤ weight (coeff a) h := Complex.normSq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p (show 0 ≤ volumeLoss S h from ENNReal.toReal_nonneg))]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono fin.ne (measure_mono sdiff_subset)) p

theorem crossing_sum (A : Finset (d → ℤ)) {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    Summable fun h => weight (coeff a) h * (crossings A h:ℝ) := by
  refine ((parseval ha).summable.mul_right (A.card:ℝ)).of_norm_bounded fun h => ?_
  have p : 0 ≤ weight (coeff a) h := Complex.normSq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) p

theorem variance_sandwich (cv : Convex ℝ S) (op : IsOpen S) (b : Bornology.IsBounded S)
    (p : 0 < u) (lt : u < 1) (ball : Metric.closedBall c u⁻¹ ⊆ S)
    (ht : θ ∈ unitCell) {B : (d → ℝ) → Finset (d → ℤ)}
    (sample : ∀ φ ∈ unitCell, ∀ i, i ∈ B φ ↔ latticeCast i + φ ∈ S)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    (1-u)^Fintype.card d * Surface.average a B ≤ excess a (B θ) ∧
    excess a (B θ) ≤ (1+u)^Fintype.card d * Surface.average a B := by
  have q := relative cv op b p lt ball ht (sample θ ht)
  have ls := loss_sum b.measure_lt_top ha
  have cs := crossing_sum (B θ) ha
  have nn (h : d → ℤ) : 0 ≤ weight (coeff a) h := Complex.normSq_nonneg _
  rw [excess,variance ha,shift_sum S op.measurableSet b.measure_lt_top B sample ha,
    ← tsum_mul_left,← tsum_mul_left]
  constructor
  · refine (ls.mul_left _).tsum_le_tsum (fun h => ?_) cs
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (q h).1 (nn h)
  · refine cs.tsum_le_tsum (fun h => ?_) (ls.mul_left _)
    rw [mul_left_comm _ (weight _ h)]
    exact mul_le_mul_of_nonneg_left (q h).2 (nn h)

theorem power (p : 0 < u) (lt : u < 1) (n : ℕ) :
    1 - 2^n*u ≤ (1-u)^n ∧ (1+u)^n ≤ 1 + 2^n*u := by
  induction n with
  | zero => simp [p.le]
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_right ih.1 (sub_nonneg.mpr lt.le)
    have b := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+u) (by linarith : 1+u ≤ 2) n
    have d := mul_le_mul_of_nonneg_right b p.le
    have e : u ≤ 2^n*u := le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num))
    rw [pow_succ,pow_succ,pow_succ]
    constructor
    · nlinarith only [a,e,show 0 ≤ 2^n*u^2 by positivity]
    · nlinarith only [d,ih.2]

theorem error {v x : ℝ} (p : 0 < u) (lt : u < 1) {n : ℕ} (pos : 0 ≤ v)
    (q : (1-u)^n*v ≤ x ∧ x ≤ (1+u)^n*v) : |x-v| ≤ 2^n*u*v := by
  have a := (mul_le_mul_of_nonneg_right (power p lt n).1 pos).trans q.1
  have b := q.2.trans (mul_le_mul_of_nonneg_right (power p lt n).2 pos)
  rw [abs_le]
  constructor <;> linarith

theorem count_error (cv : Convex ℝ S) (op : IsOpen S) (b : Bornology.IsBounded S)
    (p : 0 < u) (lt : u < 1) (ball : Metric.closedBall c u⁻¹ ⊆ S)
    (ht : θ ∈ unitCell) (sample : ∀ i, i ∈ A ↔ latticeCast i + θ ∈ S) (h : d → ℤ) :
    |(crossings A h:ℝ) - volumeLoss S h| ≤ 2^Fintype.card d*u*volumeLoss S h :=
  error p lt ENNReal.toReal_nonneg (relative cv op b p lt ball ht sample h)

theorem variance_error (cv : Convex ℝ S) (op : IsOpen S) (b : Bornology.IsBounded S)
    (p : 0 < u) (lt : u < 1) (ball : Metric.closedBall c u⁻¹ ⊆ S)
    (ht : θ ∈ unitCell) {B : (d → ℝ) → Finset (d → ℤ)}
    (sample : ∀ φ ∈ unitCell, ∀ i, i ∈ B φ ↔ latticeCast i + φ ∈ S)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    |excess a (B θ) - Surface.average a B| ≤ 2^Fintype.card d*u*Surface.average a B :=
  error p lt ENNReal.toReal_nonneg (variance_sandwich cv op b p lt ball ht sample ha)

end Lattice.Relative
