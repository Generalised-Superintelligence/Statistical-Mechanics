module

public import Dipolar.RunPerturbation
public import Dipolar.StripePeriod

/-!
# The cost of a wall displacement is supported on odd harmonics

At separation zero the two changes cancel. At separation h both
neighbors of the moved spin have positive sign. Every other nonzero
residue pairs a positive and a negative contribution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.RunPerturbation
open Dipolar.Board (Phase rotate color)
open Dipolar.StripeMinimum (orbitLaw)
open Dipolar.PlaneKernel (Site)

namespace Dipolar.OddHarmonic

variable {h n : ℕ} (p : 0 < h)

theorem phase (j : ℕ) (q : j < 2*h) :
    color ((rotate p ^ j) (root p)) = if j < h then -1 else 1 := by
  by_cases a : j < h
  · rw [root,StripePeriod.start p j a,ite_eq_left a]
    rfl
  · rw [root,ite_eq_right a,← Nat.sub_add_cancel (show h ≤ j by omega),
      pow_add,Equiv.Perm.mul_apply,Board.full_turn,StripePeriod.start p (j-h) (by omega)]
    rfl

theorem moved (j : ℕ) (l : 0 < j) (q : j < 2*h) :
    (rotate p ^ j) (root p) ≠ root p := by
  by_cases a : j < h
  · rw [root,StripePeriod.start p j a]
    exact fun e => l.ne' (congrArg (fun y => (Prod.fst y).val) e)
  · have g := phase p j q
    rw [ite_eq_right a] at g
    intro r
    rw [r] at g
    norm_num [root,color] at g

theorem reverse (j : ℕ) (q : j ≤ 2*h) :
    (rotate p ^ j).symm = rotate p ^ (2*h-j) := by
  apply Equiv.ext
  intro y
  apply (rotate p ^ j).injective
  rw [Equiv.apply_symm_apply,← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le q,
    StripePeriod.turn]
  rfl

theorem cancellation (j : ℕ) (q : j < 2*h) :
    color ((rotate p ^ j) (root p)) + tint p ((rotate p ^ j).symm (root p)) =
      if j = h then 2 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl|b
  · rw [pow_zero,ite_eq_right (Ne.symm p.ne')]
    change color (root p) + tint p (root p) = 0
    norm_num [root,color,tint,raised]
  rw [reverse p j q.le,RunPerturbation.change,ite_eq_right (moved p _ (by omega) (by omega)),
    phase p _ q,phase p _ (by omega)]
  split_ifs <;> norm_num
  all_goals omega

theorem evaluation (n : ℕ) :
    color ((rotate p ^ n) (root p)) + tint p ((rotate p ^ n).symm (root p)) =
      if n % (2*h) = h then 2 else 0 := by
  have z : rotate p ^ (n % (2*h)) = rotate p ^ n := by
    calc
      _ = rotate p ^ (n % (2*h)) * rotate p ^ (2*h * (n/(2*h))) := by
        rw [pow_mul,StripePeriod.turn,one_pow,mul_one]
      _ = _ := by rw [← pow_add,Nat.mod_add_div]
  rw [← z,cancellation p _ (Nat.mod_lt _ (by omega))]

theorem pair_shift (a : Site) :
    pair (tilted p) a = pair (orbitLaw p false) a + (h:ℝ)⁻¹ *
      (color ((rotate p ^ a.1) (root p)) + tint p ((rotate p ^ a.1).symm (root p))) := by
  have meas : Measurable (fun x => spin 0 x * spin a x) := (spin_meas _).mul (spin_meas _)
  rw [pair,pair,tilted,orbitLaw,
    integral_map (measurable_of_countable _).aemeasurable
      meas.aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable
      meas.aestronglyMeasurable,average p,average p]
  have g (y : Phase h) : spin 0 (block p y) = tint p y := by simp [spin,block,tint]
  have e (y : Phase h) : spin 0 (StripeGeometry.sample p false y) = color y := by
    simp [spin,StripeGeometry.sample,Board.coord,color]
  simp_rw [g,e]
  change (2*(h:ℝ))⁻¹ * (∑ y, tint p y * tint p ((rotate p ^ a.1) y)) =
    (2*(h:ℝ))⁻¹ * (∑ y, color y * color ((rotate p ^ a.1) y)) + _
  rw [RunPerturbation.correlation]
  ring

theorem longitudinal (n : ℕ) :
    pair (tilted p) (n,0) = pair (orbitLaw p false) (n,0) +
      if n % (2*h) = h then 2/(h:ℝ) else 0 := by
  rw [pair_shift]
  simp only [zpow_natCast,evaluation]
  split <;> ring

theorem transverse (n : ℕ) :
    pair (tilted p) (0,n) = pair (orbitLaw p false) (0,n) := by
  rw [pair_shift]
  rw [show ((0,n):Site).1 = 0 by rfl,zpow_zero]
  have z : color (root p) + tint p (root p) = 0 := by norm_num [root,color,tint,raised]
  change _ + _ * (color (root p) + tint p (root p)) = _
  rw [z,mul_zero,add_zero]

end Dipolar.OddHarmonic
