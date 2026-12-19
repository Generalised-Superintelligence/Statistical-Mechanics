module

public import Thermal.InvariantLaw

/-!
# Keeping the exchange signal in the error budget

The absolute-value estimate for the exchange costs four units per
site. Retaining its sign instead makes a wrong width pay an amount
proportional to the displacement of the exchange. We work directly
with the spins in the true conditional distribution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Specification Thermal.SquareSignal Thermal.Periodic
open Thermal.Patterns Thermal.BlockSupport Thermal.PeriodCode Thermal.WindowTest
open Thermal.ExchangeError Thermal.CodedPressure Thermal.Pure Thermal.DefectBound

namespace Thermal.TiltedBudget

def field (A : Finset Plane) (x : State) := ∑ i ∈ A, signal x i

def score (P : State → Prop) (S A B : Finset Plane) (u J K : ℝ) (q x : State) :=
  u * number P S B x + (K-J) * (field A q - field A x)

variable {J K β κ u : ℝ} {n : ℕ} {q : State} {P : State → Prop}
variable {A B S : Finset Plane} {μ : Law Plane}

theorem continuous_signal (i : Plane) : Continuous (fun x => signal x i) := by
  unfold signal Cuts.pair
  exact (continuous_finsetSum _ fun _ _ => (continuous_sign _).mul (continuous_sign _)).div_const _

theorem continuous_field (A : Finset Plane) : Continuous (field A) :=
  continuous_finsetSum _ fun i _ => continuous_signal i

theorem continuous_score (P : State → Prop) (S A B : Finset Plane) (u J K : ℝ)
    (q : State) : Continuous (score P S A B u J K q) :=
  (continuous_const.mul (continuous_number P S B)).add
    (continuous_const.mul (continuous_const.sub (continuous_field A)))

theorem row (J K : ℝ) (A : Finset Plane) (x : State) :
    (K-J) * field A x ≤ gain (dipolar J) (dipolar K) A x +
      (leak (dipolar J) A + leak (dipolar K) A) / 2 := by
  have e (i : Plane) : rowGain (dipolar J) (dipolar K) i x = (K-J) * signal x i :=
    gain_eq (s := 3) (by norm_num) J K i x
  simpa only [e,← mul_sum,field] using row_gain_bound (dipolar J) (dipolar K) A x

theorem tilted (J K : ℝ) (A : Finset Plane) (q b : State) (x : Config A) :
    pinnedScore (dipolar J) A q (baseline A q) - pinnedScore (dipolar J) A q x +
    (K-J) * (field A q - field A (patch A b x)) ≤ boundary J K A +
      pinnedScore (dipolar K) A b (baseline A q) - pinnedScore (dipolar K) A b x := by
  have a := row J K A (patch A q (baseline A q))
  have c := row K J A (patch A b x)
  have w (J : ℝ) (b : State) (z : Config A) :=
    abs_le.mp (inside_error (dipolar J) A (patch A b z))
  have r := (w J q (baseline A q)).2
  have s := (w J q x).1
  have t := (w K b (baseline A q)).1
  have v := (w K b x).2
  simp only [gain,inside_patch] at a c r s t v
  rw [fill] at a
  unfold pinnedScore boundary
  linarith only [a,c,r,s,t,v]

theorem pay (hq : P q) (periodic : ∀ r, P r → Repeats n r)
    (cost : Pays J P (enlarge n S) κ) (lo : 0 ≤ u) (hi : u ≤ κ)
    (c : Covers A B S) (K : ℝ) (b : State) (x : Config A) :
    score P S A B u J K q (patch A b x) + (κ-u) * errors A (bits n A q x) ≤
    boundary J K A + pinnedScore (dipolar K) A b (baseline A q) - pinnedScore (dipolar K) A b x := by
  obtain ⟨fin,r⟩ := cost _ hq A (patch A q x) (fun j h => by simp [patch,h])
  have a := bound (contains n S) c b q x fin
  have d := PeriodCode.count periodic (by simp [enlarge] : (0:Plane) ∈ enlarge n S)
    (by simp [enlarge]) A q x fin
  have k := add_le_add (mul_le_mul_of_nonneg_left a lo)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d : (_:ℝ) ≤ _) (sub_nonneg.mpr hi))
  apply le_trans _ (tilted J K A q b x)
  rw [score,pinnedScore,pinnedScore,fill]
  linarith only [r,k]

theorem gibbs (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (lo : 0 ≤ u) (hi : u ≤ κ) (c : Covers A B S) (law : IsGibbs (dipolar K) β μ) :
    (∫ x, score P S A B u J K q x ∂(μ : Measure State)) ≤
      boundary J K A + A.card * rate β (κ-u) := by
  have h (b : State) : resample (dipolar K) β A (score P S A B u J K q) b ≤
      boundary J K A + A.card * rate β (κ-u) := by
    simpa only [resample,weights,Gibbs.avg] using
      expectation temp p q (pinnedScore (dipolar K) A b)
        (fun x => score P S A B u J K q (patch A b x)) (baseline A q)
        (κ-u) (boundary J K A) (pay hq periodic cost lo hi c K b)
  have cont := continuous_score P S A B u J K q
  rw [law A _ cont]
  refine (integral_mono ((continuous_resample (dipolar K) β A cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _) h).trans ?_
  rw [integral_const,probReal_univ,one_smul]

end Thermal.TiltedBudget
