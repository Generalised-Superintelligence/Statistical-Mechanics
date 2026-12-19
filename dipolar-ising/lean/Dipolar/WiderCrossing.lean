module

public import Dipolar.WallIsolation

/-!
# Thermal displacement at every later staggered crossing

At the energy of the wider phase's wall square the narrower
phase has no excitations. Dividing the signed density difference
by the slope separation gives the coefficient minus h over two.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.BlockCount Dipolar.Coexistence Dipolar.GibbsEnergy
open Thermal Thermal.SquareSignal Thermal.StripeSignal Thermal.Pure
open Thermal.StationaryResponse
open scoped Classical
open Dipolar.WallIsolation Dipolar.TiedBackground
open Dipolar.WallSpectrum (energy)
namespace Dipolar.WiderCrossing

def gap (h : ℕ) := min (energy h - energy (h+1)) (46/1000)

def location (h : ℕ) (J : ℝ → ℝ) :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    |exp (β*energy (h+1)) * (β*(J β⁻¹ - exchange true h)) - (-(h:ℝ)/2)| ≤ C * exp (-(β*r))

variable {h : ℕ} {a B : ℝ} {J : ℝ → ℝ} {f : Pattern h true → TwinSlopes.Laws}

theorem positive (u : 0 < h) : 0 < gap h :=
  lt_min (sub_pos.mpr (WallSpectrum.decrease u)) (by norm_num)

theorem zero : density (fun _ => False) 0 := by
  exact ⟨0,fun D => by simp [places]⟩

theorem narrow (b : 2 ≤ h) :
    isolated (exchange true h) (phase h) (fun _ => False) (energy (h+1)) (gap h) := by
  refine ⟨fun _ p => p.elim,fun D y g z _ => ?_⟩
  have u := WallIsolation.least b (.inl rfl) g z
  unfold gap
  linarith only [u,min_le_left (energy h - energy (h+1)) (46/1000)]

theorem wide (b : 2 ≤ h) :
    isolated (exchange true h) (phase (h+1)) (anchor (h+1)) (energy (h+1)) (gap h) := by
  refine ⟨block (by omega) _,fun D y g z e => ?_⟩
  have u := WallIsolation.gap b (.inr rfl) g z e
  unfold gap
  linarith only [u,min_le_right (energy h - energy (h+1)) (46/1000)]

theorem expand (b : 2 ≤ h) (p : Coexistence.Curve h true a B J f) : location h J := by
  have l : 0 < h := by omega
  obtain ⟨c⟩ := SpinCutoff.exists_choice l true
  obtain ⟨r,C,u,v,t⟩ := CrossingCoefficient.coefficient p (positive l)
    (le_refl (0:ℝ)) (by positivity : (0:ℝ) ≤ 1/↑(h+1:ℕ))
    (LabelSlope.right c.pos true false) (LabelSlope.right c.pos true true)
    (level_of_isolated c _ zero (narrow b))
    (level_of_isolated c _ (frequency (Nat.succ_pos h)) (wide b))
  have d := (Crossing.separation_bounds l).1
  refine ⟨r,C/Crossing.separation h,u,div_pos v d,?_⟩
  filter_upwards [t] with β e
  rw [div_mul_eq_mul_div,le_div_iff₀ d,← abs_of_pos d,← abs_mul]
  have m : (-(h:ℝ)/2) * Crossing.separation h = 0 - 1/↑(h+1:ℕ) := by
    unfold Crossing.separation
    push_cast
    field_simp
    ring
  rw [sub_mul,m,mul_assoc,mul_right_comm β]
  exact e

theorem below (b : 2 ≤ h) (x : location h J) : ∀ᶠ β : ℝ in atTop, J β⁻¹ < exchange true h := by
  obtain ⟨r,C,u,_,v⟩ := x
  have l := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (StripCooling.linear u))).const_mul C
  rw [mul_zero] at l
  have d : 0 < (h:ℝ)/2 := by
    have : 0 < h := by omega
    positivity
  filter_upwards [v,eventually_gt_atTop (0:ℝ),l.eventually (gt_mem_nhds d)] with β e k j
  change C * exp (-(β*r)) < (h:ℝ)/2 at j
  by_contra! q
  have z := mul_nonneg (exp_pos (β*energy (h+1))).le (mul_nonneg k.le (sub_nonneg.mpr q))
  linarith only [z,j,(abs_le.mp e).2]

theorem transition (b : 2 ≤ h) :
    ∃ a B J f, Coexistence.Curve h true a B J f ∧ location h J ∧
      ∀ᶠ β : ℝ in atTop, J β⁻¹ < exchange true h := by
  obtain ⟨a,B,J,f,p⟩ := Coexistence.transition (by omega : 0 < h) true
  have q := expand b p
  exact ⟨a,B,J,f,p,q,below b q⟩

end Dipolar.WiderCrossing
