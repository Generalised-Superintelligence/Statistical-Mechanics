module

public import Thermal.ExchangeStrict
public import Thermal.ResponseInterval

/-!
# Exactly which exchange derivatives are realized by equilibrium laws?

All intermediate slopes occur, including both one-sided derivatives.
This is a statement about the full infinite-volume pressure.
-/

@[expose] public section
noncomputable section
open Set Thermal.Specification Thermal.SquareSignal Thermal.Pure
open Thermal.TiltedDensity Thermal.StationaryResponse Thermal.Periodic

namespace Thermal.PressureInterval

variable {β J b : ℝ} {μ : Law Plane}

def left (β J : ℝ) := derivWithin (pressure 3 β) (Iio J) J / β

def right (β J : ℝ) := derivWithin (pressure 3 β) (Ioi J) J / β

def realizes (β J b : ℝ) := ∃ μ, At β J μ ∧ response μ = b

theorem tangent (temp : 0 < β) (law : At β J μ) (K : ℝ) :
    pressure 3 β J + β * response μ * (K-J) ≤ pressure 3 β K := by
  unfold pressure
  linarith only [mul_le_mul_of_nonneg_left (ExchangeStrict.tangent temp law K) temp.le]

theorem convex (temp : 0 < β) : ConvexOn ℝ univ (pressure 3 β) :=
  Kink.pressure_convex (by norm_num : ((2 : ℕ):ℝ) < 3) temp

theorem bound (temp : 0 < β) (law : At β J μ) :
    left β J ≤ response μ ∧ response μ ≤ right β J := by
  have h := Kink.one_sided (convex temp) J (β * response μ) (β * response μ)
    (fun K _ => tangent temp law K) (fun K _ => tangent temp law K)
  rw [left,right,div_le_iff₀ temp,le_div_iff₀ temp,mul_comm (response μ)]
  exact h

theorem ordered (temp : 0 < β) (J : ℝ) : left β J ≤ right β J := by
  obtain ⟨μ,q⟩ := exists_at β J
  exact le_trans (bound temp q).1 (bound temp q).2

theorem lower (temp : 0 < β) (J : ℝ) : realizes β J (left β J) := by
  have a : Iio J ⊆ meets β (Iic (left β J)) := by
    intro K h
    obtain ⟨μ,r⟩ := exists_at β K
    refine ⟨μ,r,?_⟩
    have o : K < J := h
    have b := (convex temp).slope_le_leftDeriv_of_mem_interior
      (mem_univ K) (by simp : J ∈ interior (univ : Set ℝ)) o
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr o)] at b
    rw [mem_Iic,left,le_div_iff₀ temp]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr o)
    linarith only [b,tangent temp r J]
  have d := closure_minimal a (closed β _ isClosed_Iic)
  rw [closure_Iio] at d
  obtain ⟨μ,q,h⟩ := d self_mem_Iic
  exact ⟨μ,q,le_antisymm h (bound temp q).1⟩

theorem upper (temp : 0 < β) (J : ℝ) : realizes β J (right β J) := by
  have a : Ioi J ⊆ meets β (Ici (right β J)) := by
    intro K h
    obtain ⟨μ,r⟩ := exists_at β K
    refine ⟨μ,r,?_⟩
    have o : J < K := h
    have b := (convex temp).rightDeriv_le_slope_of_mem_interior
      (by simp : J ∈ interior (univ : Set ℝ)) (mem_univ K) o
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr o)] at b
    rw [mem_Ici,right,div_le_iff₀ temp]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr o)
    linarith only [b,tangent temp r J]
  have d := closure_minimal a (closed β _ isClosed_Ici)
  rw [closure_Ioi] at d
  obtain ⟨μ,q,h⟩ := d self_mem_Ici
  exact ⟨μ,q,le_antisymm (bound temp q).2 h⟩

theorem exact_range (temp : 0 < β) (J b : ℝ) :
    realizes β J b ↔ b ∈ Icc (left β J) (right β J) := by
  constructor
  · rintro ⟨μ,h,rfl⟩
    exact bound temp h
  · rintro ⟨l,r⟩
    obtain ⟨μ,p,e⟩ := lower temp J
    obtain ⟨ν,q,f⟩ := upper temp J
    exact ResponseInterval.fill p q (e.le.trans l) (r.trans f.ge)

theorem disjoint (temp : 0 < β) {K : ℝ} (o : J < K) :
    right β J + ExchangeStrict.slope β J K * (K-J) ≤ left β K := by
  obtain ⟨μ,p,e⟩ := upper temp J
  obtain ⟨ν,q,f⟩ := lower temp K
  rw [← e,← f]
  exact ExchangeStrict.increase temp o p q

end Thermal.PressureInterval
