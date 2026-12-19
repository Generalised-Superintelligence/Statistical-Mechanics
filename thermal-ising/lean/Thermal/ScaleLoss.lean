module

public import Thermal.CellFluctuation

/-!
# A sum over dyadic scales for the exchange transition

The losses are local, nonnegative, and independent of a centering
constant. Their partial sums record precisely how much block variance
is lost in passing to larger scales. The total loss determines whether
a fixed variance threshold can persist.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Thermal.SquareSignal Thermal.Pure
open Thermal.StationaryResponse Thermal.SignalVariance Thermal.PressureInterval
open Thermal.TiltedDensity Thermal.BlockAverage Thermal.VarianceCriterion
open Thermal.PeriodicDefects

namespace Thermal.ScaleLoss

variable {μ : Law Plane} {m β J c : ℝ} {n : ℕ}

def side (n k : ℕ) := 2^k * n

def spent (μ : Law Plane) (n k : ℕ) :=
  ∑ j ∈ Finset.range k, loss μ (side n j) 2

theorem grow (p : 0 < n) (k : ℕ) : k ≤ side n k := by
  have v := Nat.lt_two_pow_self (n := k)
  exact v.le.trans (Nat.le_mul_of_pos_right _ p)

theorem telescope (inv : Invariant μ) (n k : ℕ) (m : ℝ) :
    spent μ n k = variance μ m n - variance μ m (side n k) := by
  induction k with
  | zero => simp [spent,side]
  | succ k h =>
    rw [spent,sum_range_succ,← spent,h,BlockAverage.split (by decide) inv _ m,
      show side n (k+1) = 2 * side n k by unfold side; ring]
    ring

theorem summable (inv : Invariant μ) (n : ℕ) :
    Summable (fun k => loss μ (side n k) 2) := by
  refine summable_of_sum_range_le (fun k => nonneg _ _ _) (c := variance μ 0 n) ?_
  intro k
  change spent μ n k ≤ _
  rw [telescope inv _ _ 0]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

theorem bound (inv : Invariant μ) (n k : ℕ) :
    spent μ n k ≤ ∑' j, loss μ (side n j) 2 :=
  (summable inv n).sum_le_tsum (Finset.range k) (fun _ _ => nonneg _ _ _)

theorem test (temp : 0 < β) (p : 0 < n) (w : realizes β J m) :
    c ≤ spread β J m ↔
      ∃ μ, At β J μ ∧ response μ = m ∧
        (∑' j, loss μ (side n j) 2) ≤ variance μ m n - c := by
  constructor
  · intro a
    obtain ⟨ν,q,b,h⟩ := attain temp w
    refine ⟨ν,q,b,le_of_tendsto ((summable q.2 n).hasSum.tendsto_sum_nat) ?_⟩
    refine Eventually.of_forall fun k => ?_
    change spent ν n k ≤ _
    rw [telescope q.2 _ _ m]
    exact sub_le_sub_left (a.trans (h (side n k) (by unfold side; positivity))) _
  · rintro ⟨ν,q,b,h⟩
    apply (sharp temp w).mp
    intro N
    refine ⟨_,grow p N,ν,q,b,?_⟩
    have a := (bound q.2 n N).trans h
    rw [telescope q.2 _ _ m] at a
    linarith

end Thermal.ScaleLoss
