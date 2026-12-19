module

public import Thermal.PressureInterval

/-!
# Inverting the exchange signal

A pressure corner corresponds exactly to a flat interval of the
continuous inverse. Strict increase between distinct exchanges allows
us to define the inverse even when one exchange admits several phases.
-/

@[expose] public section
noncomputable section
open Set Thermal.Specification Thermal.SquareSignal Thermal.Pure Thermal.Periodic
open Thermal.TiltedDensity Thermal.StationaryResponse Thermal.PressureInterval

namespace Thermal.InverseResponse

def rangeAt (β : ℝ) := {b | ∃ J, realizes β J b}

open Classical in
def inverse (β b : ℝ) := if h : b ∈ rangeAt β then Classical.choose h else (0:ℝ)

variable {β J K a b : ℝ}

theorem single (temp : 0 < β) (p : realizes β J b) (q : realizes β K b) : J = K := by
  obtain ⟨μ,h,x⟩ := p
  obtain ⟨ν,r,y⟩ := q
  exact ExchangeStrict.unique temp h r (x.trans y.symm)

theorem belongs (h : b ∈ rangeAt β) : realizes β (inverse β b) b := by
  rw [inverse,dite_eq_left h]
  exact Classical.choose_spec h

theorem at_response (temp : 0 < β) (p : realizes β J b) : inverse β b = J :=
  single temp (belongs ⟨J,p⟩) p

theorem order (temp : 0 < β) (p : realizes β J a) (q : realizes β K b) (o : a ≤ b) :
    J ≤ K := by
  obtain ⟨μ,h,rfl⟩ := p
  obtain ⟨ν,r,rfl⟩ := q
  exact le_of_not_gt (fun z => o.not_gt (ExchangeStrict.strict temp z r h))

theorem monotone (temp : 0 < β) : MonotoneOn (inverse β) (rangeAt β) :=
  fun _ p _ q => order temp (belongs p) (belongs q)

theorem continuous (temp : 0 < β) : ContinuousOn (inverse β) (rangeAt β) := by
  intro b h
  obtain ⟨μ,r,e⟩ := belongs h
  apply Metric.continuousWithinAt_iff.mpr
  intro ε z
  let J := inverse β b
  obtain ⟨ν,l⟩ := exists_at β (J - ε/2)
  obtain ⟨ρ,u⟩ := exists_at β (J + ε/2)
  have p := (ExchangeStrict.strict temp (show J-ε/2 < J by linarith) l r).trans_eq e
  have q := e.symm.trans_lt (ExchangeStrict.strict temp (show J < J+ε/2 by linarith) r u)
  refine ⟨min (b-response ν) (response ρ-b),lt_min (sub_pos.mpr p) (sub_pos.mpr q),?_⟩
  intro a w d
  rw [Real.dist_eq,abs_lt] at d ⊢
  obtain ⟨d₁,d₂⟩ := d
  have f := order temp ⟨ν,l,rfl⟩ (belongs w)
    (by linarith only [d₁,min_le_left (b-response ν) (response ρ-b)])
  have g := order temp (belongs w) ⟨ρ,u,rfl⟩
    (by linarith only [d₂,min_le_right (b-response ν) (response ρ-b)])
  change -ε < inverse β a - J ∧ inverse β a - J < ε
  constructor <;> linarith only [f,g,z]

theorem fiber (temp : 0 < β) (J : ℝ) :
    {b | b ∈ rangeAt β ∧ inverse β b = J} = Icc (left β J) (right β J) := by
  ext b
  rw [← exact_range temp]
  constructor
  · rintro ⟨p,rfl⟩
    exact belongs p
  · exact fun p => ⟨⟨J,p⟩,at_response temp p⟩

theorem corner (temp : 0 < β) (p : a ∈ rangeAt β) (q : b ∈ rangeAt β)
    (o : a < b) (same : inverse β a = inverse β b) :
    let J := inverse β a
    β * (b-a) ≤ derivWithin (pressure 3 β) (Ioi J) J - derivWithin (pressure 3 β) (Iio J) J ∧
      ¬ DifferentiableAt ℝ (pressure 3 β) J := by
  have h := ((exact_range temp _ _).mp (belongs p)).1
  have z := ((exact_range temp _ _).mp (belongs q)).2
  rw [← same] at z
  rw [left,div_le_iff₀ temp] at h
  rw [right,le_div_iff₀ temp] at z
  have u : β * (b-a) ≤ derivWithin (pressure 3 β) (Ioi (inverse β a)) (inverse β a) -
      derivWithin (pressure 3 β) (Iio (inverse β a)) (inverse β a) := by linarith only [h,z]
  refine ⟨u,fun d => ?_⟩
  rw [d.derivWithin (uniqueDiffWithinAt_Ioi _),d.derivWithin (uniqueDiffWithinAt_Iio _),
    sub_self] at u
  exact (mul_pos temp (sub_pos.mpr o)).not_ge u

end Thermal.InverseResponse
