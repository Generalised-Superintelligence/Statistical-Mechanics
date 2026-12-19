module

public import Dipolar.EdgeGradient

/-!
# The second cost among distinct lengths

The two integer minimizers of a tie count separately. Both minimizing
lengths and the cost difference are independent of the exchange.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
namespace Dipolar.RunnerUp

def second (w : ℕ) :=
  if 1 < first w ∧ -step w (first w - 1) ≤ step w (first w)
  then first w - 1 else first w + 1

def gap (w : ℕ) := U w 0 (second w) - E w 0

theorem adjacent (w : ℕ) :
    (1 < first w ∧ second w = first w - 1) ∨ second w = first w + 1 := by
  unfold second
  split <;> tauto

theorem valid (w : ℕ) : 0 < second w ∧ second w ≠ first w := by
  rcases adjacent w with h | h <;> omega

theorem value (w : ℕ) (J : ℝ) : U w J (second w) = E w J + gap w := by
  unfold gap E
  linarith only [RunLength.increment w (second w) J 0, RunLength.increment w (first w) J 0]

variable {w n : ℕ}

theorem nonneg (hw : 0 < w) : 0 ≤ gap w :=
  sub_nonneg.mpr (RunLength.minimum hw (valid w).1 0).1

private lemma backward (h : 1 < first w) (J : ℝ) :
    U w J (first w-1) = E w J + -step w (first w-1) := by
  have e := RunEnergy.succ w J (first w-1)
  rw [Nat.sub_add_cancel (by omega)] at e
  unfold E step
  linarith only [e]

private lemma forward (w : ℕ) (J : ℝ) :
    U w J (first w+1) = E w J + step w (first w) := RunEnergy.succ _ _ _

theorem right (w : ℕ) : gap w ≤ step w (first w) := by
  unfold gap second
  split
  · next h => rw [backward h.1]; linarith only [h.2]
  · rw [forward]; linarith

theorem left (h : 1 < first w) : gap w ≤ -step w (first w-1) := by
  unfold gap second
  split
  · rw [backward h]; linarith
  · next g => rw [forward]; exact le_of_not_ge (fun d => g ⟨h, by linarith⟩)

theorem alternatives (h : 1 < first w) :
    gap w = -step w (first w-1) ∨ gap w = step w (first w) := by
  unfold gap
  rcases adjacent w with d|d
  · left; rw [d.2,backward h]; ring
  · right; rw [d,forward]; ring

theorem lower (hw : 0 < w) (hn : 0 < n) (d : n ≠ first w) (J : ℝ) :
    E w J + gap w ≤ U w J n := by
  rcases lt_or_gt_of_ne d with l|r
  · have g : 1 < first w := by omega
    calc
      _ ≤ U w J (first w-1) := by rw [backward g]; exact add_le_add_right (left g) _
      _ ≤ _ := by
        rcases eq_or_lt_of_le (show n ≤ first w - 1 by omega) with rfl|t
        · exact le_rfl
        exact (RunLength.before hw hn t (by omega) J).le
  calc
    _ ≤ U w J (first w+1) := by rw [forward]; exact add_le_add_right (right w) _
    _ ≤ _ := by
      rcases eq_or_lt_of_le (show first w+1 ≤ n by omega) with rfl|t
      · exact le_rfl
      exact (RunLength.after hw (Nat.lt_succ_self _) t J).le

theorem tie (hw : 0 < w) : gap w = 0 ↔ 4 * tail (first w) = line w := by
  constructor
  · intro e
    have h := (RunLength.minimum hw (valid w).1 0).2.mp (by rw [value,e,add_zero])
    by_contra g
    rw [RunLength.lengths, ite_eq_right g, Finset.mem_singleton] at h
    exact (valid w).2 h
  intro e
  exact le_antisymm (by simpa [step,e] using right w) (nonneg hw)

end Dipolar.RunnerUp
