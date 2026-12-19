module

public import Thermal.PeriodCode

/-!
# A binary comparison pressure

Use the pressure of the independent error bits as a supporting
functional. The score being bounded can have arbitrary correlations.
The argument gives both a pressure estimate and an estimate on the
expectation of any observable paid for by the score deficit.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Specification Thermal.SquareSignal Thermal.PeriodCode

namespace Thermal.CodedPressure

variable {A : Finset Plane} {n : ℕ} {β : ℝ}

def penalty (n : ℕ) (A : Finset Plane) (q : State) (c : ℝ) (x : Config A) :=
  -(c * errors A (bits n A q x))

def rate (β c : ℝ) := log (1 + exp (-(β*c))) / β

theorem exact_cost (p : 0 < n) (A : Finset Plane) (q : State) (β c : ℝ) :
    Gibbs.free β (penalty n A q c) = A.card * rate β c := by
  have e (x : Config A) : β * penalty n A q c x =
      -(β*c) * errors A (bits n A q x) := by unfold penalty; ring
  unfold Gibbs.free Gibbs.Z rate
  simp_rw [e]
  rw [generating p,Real.log_pow,mul_div_assoc]

theorem lower (temp : 0 < β) (g : Config A → ℝ) (x₀ : Config A) :
    g x₀ ≤ Gibbs.free β g := by
  have h : exp (β * g x₀) ≤ Gibbs.Z β g :=
    single_le_sum (f := fun y => exp (β * g y)) (fun _ _ => (exp_pos _).le) (mem_univ _)
  rw [Gibbs.free,le_div_iff₀ temp,mul_comm,← Real.exp_le_exp,exp_log (Gibbs.Zpos _ _)]
  exact h

theorem comparison (temp : 0 < β) (p : 0 < n) (q : State)
    (g d : Config A → ℝ) (c L : ℝ)
    (pay : ∀ x, d x ≤ L + penalty n A q c x - g x) :
    Gibbs.free β g + Gibbs.avg β g d ≤ L + A.card * rate β c := by
  have h := Gibbs.mono β g pay
  rw [Gibbs.sub,Gibbs.add,Gibbs.const] at h
  have b := Gibbs.support β g (penalty n A q c) temp
  rw [Gibbs.sub,exact_cost p] at b
  linarith

theorem expectation (temp : 0 < β) (p : 0 < n) (q : State)
    (g d : Config A → ℝ) (x₀ : Config A) (c L : ℝ)
    (pay : ∀ x, d x + c * errors A (bits n A q x) ≤ L + g x₀ - g x) :
    Gibbs.avg β g d ≤ L + A.card * rate β c := by
  have b := comparison temp p q g d c (L+g x₀) (fun x => by
    unfold penalty
    linarith only [pay x])
  linarith only [b,lower temp g x₀]

theorem exponential (temp : 0 < β) (c : ℝ) : rate β c ≤ exp (-(β*c)) / β := by
  apply div_le_div_of_nonneg_right _ temp.le
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + exp (-(β*c)) by positivity)]

end Thermal.CodedPressure
