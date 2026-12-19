module

public import Thermal.BlockSignal

/-!
# Confinement to the interval of equilibrium responses

For each Gibbs measure the observed exchange signal approaches this
interval in mean distance. Stationarity of the measure is unnecessary.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open Thermal.Specification Thermal.SquareSignal Thermal.Pure Thermal.Periodic
open Thermal.LocalSignal Thermal.PressureInterval Thermal.BlockSignal

namespace Thermal.SignalTails

variable {β J K b ε : ℝ} {μ : ℕ → Law Plane}

theorem above (temp : 0 < β) (J : ℝ) (p : 0 < ε) :
    ∃ K > J, pressure 3 β K - pressure 3 β J <
      β * (K-J) * (right β J + ε) := by
  by_contra! h
  have a := (Kink.one_sided (convex temp) J (β * left β J) (β * (right β J + ε))
    (fun y hy => by
      obtain ⟨μ,r,e⟩ := lower temp J
      rw [← e]
      exact tangent temp r y)
    (fun y hy => by linarith only [h y hy])).2
  have e : β * right β J = derivWithin (pressure 3 β) (Ioi J) J :=
    mul_div_cancel₀ _ temp.ne'
  linarith only [a,e,mul_pos temp p]

theorem below (temp : 0 < β) (J : ℝ) (p : 0 < ε) :
    ∃ K < J, pressure 3 β K - pressure 3 β J <
      β * (K-J) * (left β J - ε) := by
  by_contra! h
  have a := (Kink.one_sided (convex temp) J (β * (left β J - ε)) (β * right β J)
    (fun y hy => by linarith only [h y hy])
    (fun y hy => by
      obtain ⟨μ,r,e⟩ := upper temp J
      rw [← e]
      exact tangent temp r y)).1
  have e : β * left β J = derivWithin (pressure 3 β) (Iio J) J :=
    mul_div_cancel₀ _ temp.ne'
  linarith only [a,e,mul_pos temp p]

def distance (l r x : ℝ) := max (l-x) 0 + max (x-r) 0

theorem continuous_distance (l r : ℝ) (n : ℕ) :
    Continuous (fun x => distance l r (read n x)) :=
  ((continuous_const.sub (LocalSignal.cont n)).max continuous_const).add
    (((LocalSignal.cont n).sub continuous_const).max continuous_const)

theorem deviation (temp : 0 < β) (law : ∀ n, IsGibbs (dipolar J) β (μ n))
    (z : K ≠ J) (gap : pressure 3 β K - pressure 3 β J < β * (K-J) * b)
    (p : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x, max ((β * (K-J)) * (read n x - b)) 0 ∂(μ n : Measure State))
      < β * |K-J| * ε := by
  have a := (price_limit temp J K).eventually (gt_mem_nhds gap)
  have h : 0 < β * |K-J| * ε :=
    mul_pos (mul_pos temp (abs_pos.mpr (sub_ne_zero.mpr z))) p
  filter_upwards [a,volume_limit.eventually (gt_mem_nhds h)] with n w r
  apply lt_of_le_of_lt _ ((normalized temp (law n) K n).trans_lt r)
  have c : Continuous (fun x => max (β * (K-J) * (read n x - b)) 0) :=
    (continuous_const.mul ((LocalSignal.cont n).sub continuous_const)).max continuous_const
  apply integral_mono (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((BlockSignal.cont _ _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  change max _ _ ≤ max _ _
  apply max_le_max _ le_rfl
  rw [mul_sub]
  exact sub_le_sub_left w.le _

theorem small (temp : 0 < β) (law : ∀ n, IsGibbs (dipolar J) β (μ n)) (p : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x, distance (left β J - ε) (right β J + ε) (read n x)
      ∂(μ n : Measure State)) < ε + ε := by
  obtain ⟨K,k,r⟩ := above temp J p
  obtain ⟨L,l,s⟩ := below temp J p
  have c := mul_pos temp (sub_pos.mpr k)
  have d := mul_pos temp (abs_pos.mpr (sub_ne_zero.mpr l.ne))
  filter_upwards [deviation temp law k.ne' r p,deviation temp law l.ne s p] with n a b
  rw [abs_of_pos (sub_pos.mpr k)] at a
  have f (x : State) : max (β*(K-J)*(read n x - (right β J + ε))) 0 =
      β*(K-J)*max (read n x - (right β J + ε)) 0 := by
    rw [mul_max_of_nonneg _ _ c.le,mul_zero]
  have g (x : State) : max (β*(L-J)*(read n x - (left β J - ε))) 0 =
      β * |L-J| * max (left β J - ε - read n x) 0 := by
    rw [mul_max_of_nonneg _ _ d.le,mul_zero,abs_of_neg (sub_neg.mpr l)]
    congr 1
    ring
  simp_rw [f,integral_const_mul] at a
  simp_rw [g,integral_const_mul] at b
  have u : Continuous (fun x => max (left β J - ε - read n x) 0) :=
    (continuous_const.sub (LocalSignal.cont n)).max continuous_const
  have v : Continuous (fun x => max (read n x - (right β J + ε)) 0) :=
    ((LocalSignal.cont n).sub continuous_const).max continuous_const
  unfold distance
  rw [integral_add (u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (v.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact add_lt_add (lt_of_mul_lt_mul_left b d.le) (lt_of_mul_lt_mul_left a c.le)

theorem limit (temp : 0 < β) (law : ∀ n, IsGibbs (dipolar J) β (μ n)) :
    Tendsto (fun n => ∫ x, distance (left β J) (right β J) (read n x) ∂(μ n : Measure State))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => Eventually.of_forall fun _ => h.trans_le (integral_nonneg
      (fun _ => add_nonneg (le_max_right ..) (le_max_right ..)))
  intro δ pos
  let e := δ / 5
  have p : 0 < e := by unfold e; positivity
  filter_upwards [small temp law p] with n h
  have le (x : State) :
      distance (left β J) (right β J) (read n x) ≤
      distance (left β J - e) (right β J + e) (read n x) + (e+e) := by
    unfold distance
    rw [add_add_add_comm]
    apply add_le_add
    · exact max_le (by linarith only [le_max_left (left β J - e - read n x) 0])
        (add_nonneg (le_max_right ..) p.le)
    · exact max_le (by linarith only [le_max_left (read n x - (right β J + e)) 0])
        (add_nonneg (le_max_right ..) p.le)
  have int (a b) := (continuous_distance a b n).integrable_of_hasCompactSupport
    (μ := (μ n : Measure State)) (HasCompactSupport.of_compactSpace _)
  have w := integral_mono (int _ _) ((int _ _).add (integrable_const (e+e))) le
  simp only [Pi.add_apply,integral_add (int ..) (integrable_const (e+e)),integral_const,
    probReal_univ,one_smul] at w
  exact w.trans_lt ((add_lt_add_left h _).trans (by unfold e; linarith))

end Thermal.SignalTails
