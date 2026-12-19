module

public import Thermal.ExchangeError
public import Thermal.WindowTest

/-!
# A defect estimate for the full Gibbs distribution

Reserve u units of the deterministic cost κ for measuring local
defects. The remainder κ-u pays for errors in period prediction.
Apply the binary pressure comparison and then the DLR identity.
The reference pattern is used only to compare energies. The actual
boundary spins can be arbitrary.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Specification Thermal.SquareSignal Thermal.Periodic
open Thermal.Patterns Thermal.BlockSupport Thermal.PeriodCode Thermal.WindowTest
open Thermal.ExchangeError Thermal.CodedPressure Thermal.Pure

namespace Thermal.DefectBound

def Pays (J : ℝ) (P : State → Prop) (T : Finset Plane) (κ : ℝ) :=
  ∀ q, P q → ∀ A : Finset Plane, ∀ y : State, (∀ j ∉ A, y j = q j) →
    (defects P T y).Finite ∧ κ * ((defects P T y).ncard : ℝ) ≤
    energy (dipolar J) A y - energy (dipolar J) A q

def baseline (A : Finset Plane) (q : State) : Config A := fun i => q i.val

def budget (J K β κ u : ℝ) (A : Finset Plane) :=
  expense J K A + A.card * rate β (κ-u)

variable {J K β κ u : ℝ} {n : ℕ} {q : State} {P : State → Prop}
variable {A B S : Finset Plane} {μ : Law Plane}

theorem fill (q : State) (A : Finset Plane) : patch A q (baseline A q) = q := by
  funext j
  simp [patch,baseline]

theorem pay (hq : P q) (periodic : ∀ r, P r → Repeats n r)
    (cost : Pays J P (enlarge n S) κ) (lo : 0 ≤ u) (hi : u ≤ κ)
    (c : Covers A B S) (K : ℝ) (b : State) (x : Config A) :
    u * number P S B (patch A b x) + (κ-u) * errors A (bits n A q x) ≤
    expense J K A + pinnedScore (dipolar K) A b (baseline A q) - pinnedScore (dipolar K) A b x := by
  obtain ⟨fin,boundary⟩ := cost _ hq A (patch A q x) (fun j h => by simp [patch,h])
  have a := bound (contains n S) c b q x fin
  have d := PeriodCode.count periodic (by simp [enlarge] : (0:Plane) ∈ enlarge n S)
    (by simp [enlarge]) A q x fin
  have k := add_le_add (mul_le_mul_of_nonneg_left a lo)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d : (_:ℝ) ≤ _) (sub_nonneg.mpr hi))
  apply le_trans _ (score_difference J K A q b (baseline A q) x)
  rw [pinnedScore,pinnedScore,fill]
  linarith only [boundary,k]

theorem conditional (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (lo : 0 ≤ u) (hi : u ≤ κ) (c : Covers A B S) (K : ℝ) (b : State) :
    u * resample (dipolar K) β A (number P S B) b ≤ budget J K β κ u A := by
  have e := expectation temp p q (pinnedScore (dipolar K) A b)
    (fun x => u * number P S B (patch A b x)) (baseline A q) (κ-u)
    (expense J K A) (pay hq periodic cost lo hi c K b)
  rw [Gibbs.scale] at e
  simpa only [resample,weights,Gibbs.avg,budget] using e

theorem gibbs (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (lo : 0 ≤ u) (hi : u ≤ κ) (c : Covers A B S) (law : IsGibbs (dipolar K) β μ) :
    u * (∫ x, number P S B x ∂(μ : Measure State)) ≤ budget J K β κ u A := by
  have cont := continuous_number P S B
  rw [law A _ cont,← integral_const_mul]
  refine (integral_mono
    ((continuous_const.mul (continuous_resample (dipolar K) β A cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const _) (conditional temp p hq periodic cost lo hi c K)).trans ?_
  rw [integral_const,probReal_univ,one_smul]

end Thermal.DefectBound
