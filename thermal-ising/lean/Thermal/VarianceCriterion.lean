module

public import Thermal.SignalVariance

/-!
# An exact criterion for a corner of the exchange pressure

A single law can achieve the sharp asymptotic variance bound at
every side length as a lower bound. Even choosing a different law for
each test square cannot improve the bound on arbitrarily large scales.
-/

@[expose] public section
noncomputable section
open Filter Set Thermal.SquareSignal Thermal.Pure Thermal.StationaryResponse
open Thermal.TiltedDensity Thermal.PressureInterval Thermal.SignalVariance Thermal.Periodic

namespace Thermal.VarianceCriterion

def persists (β J m c : ℝ) :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ μ, At β J μ ∧ response μ = m ∧ c ≤ variance μ m n

def jump (β J : ℝ) :=
  derivWithin (pressure 3 β) (Ioi J) J - derivWithin (pressure 3 β) (Iio J) J

variable {β J m c : ℝ}

theorem formula (temp : 0 < β) (J : ℝ) :
    jump β J = β * (right β J - left β J) := by
  rw [jump,right,left,mul_sub,mul_div_cancel₀ _ temp.ne',mul_div_cancel₀ _ temp.ne']

theorem uniform (temp : 0 < β) (w : realizes β J m) (h : spread β J m < c) :
    ∀ᶠ n in atTop, ∀ μ, At β J μ → response μ = m → variance μ m n < c := by
  classical
  have chooseLaw (n : ℕ) : ∃ μ, At β J μ ∧ response μ = m ∧
      ((∃ ν, At β J ν ∧ response ν = m ∧ c ≤ variance ν m n) → c ≤ variance μ m n) := by
    by_cases a : ∃ ν, At β J ν ∧ response ν = m ∧ c ≤ variance ν m n
    · obtain ⟨ν,p,q,r⟩ := a
      exact ⟨ν,p,q,fun _ => r⟩
    obtain ⟨ν,p,q⟩ := w
    exact ⟨ν,p,q,fun r => (a r).elim⟩
  choose ν law mean best using chooseLaw
  filter_upwards [eventual temp law mean h] with n r
  exact fun μ q e => lt_of_not_ge fun a => r.not_ge (best n ⟨μ,q,e,a⟩)

theorem sharp (temp : 0 < β) (w : realizes β J m) :
    persists β J m c ↔ c ≤ spread β J m := by
  constructor
  · intro p
    by_contra! h
    obtain ⟨N,q⟩ := eventually_atTop.1 (uniform temp w h)
    obtain ⟨n,k,μ,g,e,a⟩ := p N
    exact (q n k μ g e).not_ge a
  · intro p N
    obtain ⟨μ,g,e,a⟩ := attain temp w
    exact ⟨N+1,Nat.le_succ N,μ,g,e,p.trans (a _ (Nat.succ_pos _))⟩

theorem size (temp : 0 < β) (h : persists β J m c) :
    2 * β * Real.sqrt c ≤ jump β J := by
  obtain ⟨_,_,μ,p,e,_⟩ := h 1
  have q := (sharp temp ⟨μ,p,e⟩).mp h
  unfold spread at q
  have a : Real.sqrt c ≤ (right β J - left β J)/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨div_nonneg (sub_nonneg.mpr (ordered temp J)) (by norm_num),
      by nlinarith only [q,sq_nonneg (right β J + left β J - 2*m)]⟩
  rw [formula temp]
  linarith only [mul_le_mul_of_nonneg_left a temp.le]

theorem criterion (temp : 0 < β) (J : ℝ) :
    0 < jump β J ↔ ∃ m c, 0 < c ∧ persists β J m c := by
  constructor
  · intro h
    rw [formula temp] at h
    have d := sub_pos.mp (pos_of_mul_pos_right h temp.le)
    let b := (left β J + right β J) / 2
    have p : left β J < b := by unfold b; linarith
    have q : b < right β J := by unfold b; linarith
    exact ⟨b,spread β J b,mul_pos (sub_pos.mpr p) (sub_pos.mpr q),
      (sharp temp ((exact_range temp _ _).mpr ⟨p.le,q.le⟩)).mpr le_rfl⟩
  · rintro ⟨m,c,p,h⟩
    exact lt_of_lt_of_le (mul_pos (by positivity) (Real.sqrt_pos.mpr p)) (size temp h)

theorem corner (temp : 0 < β) (p : 0 < c) (h : persists β J m c) :
    ¬ DifferentiableAt ℝ (pressure 3 β) J := by
  intro d
  have q := (criterion temp J).mpr ⟨_,_,p,h⟩
  rw [jump,d.derivWithin (uniqueDiffWithinAt_Ioi _),
    d.derivWithin (uniqueDiffWithinAt_Iio _),sub_self] at q
  exact lt_irrefl _ q

end Thermal.VarianceCriterion
