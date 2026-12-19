module

public import Thermal.PowerJump
public import Thermal.ExpClose

/-!
# How the first unequal coefficient determines the latent heat
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set Thermal.ExpClose
namespace Thermal.EnergyLaw

variable {p B d : ℝ} {Z H R J U : ℝ → ℝ}

theorem asymptotic (t : Close R (fun _ => 1))
    (i : ∀ᶠ β : ℝ in atTop, H β = (deriv Z β - Z β * β⁻¹)*R β)
    (l : Close (wave B (Z)) (fun _ => d))
    (s : Close (wave B (deriv (Z))) (fun _ => -B*d)) :
    Close (wave B (H)) (fun β => -(B + β⁻¹)*d) := by
  have e := s.sub (l.mul Bounded.inv)
  have v : Bounded (fun x => -B*d - d*x⁻¹) := by
    refine ⟨|(-B)*d| + |d| + 1,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x u
    have i := inv_le_one_of_one_le₀ u
    refine (abs_sub ..).trans ?_
    rw [abs_mul d, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le u))]
    linarith only [mul_le_of_le_one_right (abs_nonneg d) i]
  refine (e.multiply t v (Bounded.const 1)).congr ?_ ?_
  · filter_upwards [i] with β x
    rw [wave, x, wave, wave]
    ring
  exact Eventually.of_forall fun x => by ring

theorem signed (m₀ : ∀ᶠ β : ℝ in atTop, H β = -β⁻¹ * deriv J β⁻¹ * U β ∧
      0 < U β ∧ |H β| ≤ PowerJump.jump p (J β⁻¹) β)
    (n : 0 < B) (e : d ≠ 0)
    (y : Close (wave B (H)) (fun β => -(B + β⁻¹)*d)) :
    ∀ᶠ β in atTop, d*H β < 0 ∧ 0 < d*deriv J β⁻¹ ∧
      0 < PowerJump.jump p (J β⁻¹) β ∧
      ¬ DifferentiableAt ℝ (fun x => Periodic.pressure p x (J β⁻¹)) β := by
  obtain ⟨r,C,o,_,s⟩ := y
  have l : Tendsto (fun β => C*exp (-(β*r))) atTop (𝓝 0) := by
    have t : Tendsto (fun x => x*r) atTop atTop := tendsto_id.atTop_mul_const o
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)).const_mul C
  have m := mul_pos n (abs_pos.mpr e)
  filter_upwards [s, l.eventually (gt_mem_nhds m), eventually_gt_atTop (0:ℝ), m₀] with β u i g v
  obtain ⟨w,δ,h₀⟩ := v
  have c : d*H β < 0 := by
    have a := mul_lt_mul_of_pos_left (lt_of_le_of_lt u i) (abs_pos.mpr e)
    rw [← abs_mul, mul_left_comm |d|, ← sq, sq_abs, wave] at a
    have j : d * H β * exp (β*B) < 0 := by
      linarith only [(abs_lt.mp a).2,mul_pos (inv_pos.mpr g) (sq_pos_of_ne_zero e)]
    exact neg_of_mul_neg_left j (exp_pos _).le
  have t : 0 < PowerJump.jump p (J β⁻¹) β :=
    lt_of_lt_of_le (abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt c))) h₀
  refine ⟨c,?_,t,fun q => ?_⟩
  · rw [w] at c
    have i : 0 < (d*deriv J β⁻¹) * (β⁻¹*U β) := by linarith only [c]
    exact pos_of_mul_pos_left i (mul_pos (inv_pos.mpr g) δ).le
  rw [PowerJump.jump, q.derivWithin (uniqueDiffWithinAt_Ioi _),
    q.derivWithin (uniqueDiffWithinAt_Iio _), sub_self] at t
  exact lt_irrefl _ t

end Thermal.EnergyLaw
