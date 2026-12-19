module

public import Dipolar.ExcitationPair

/-!
# Uniform level spacing across the ordinary stripe bands

Only integer widths are sampled. Exchange strengths, translations and
orientations can be chosen independently at each width.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.MixedStripe (columns)
open Dipolar.RunEnergy (U expense)
open Dipolar.RunLength (first E)
open Dipolar.RunnerUp (second gap)
open Dipolar.LengthScale (center)
open Dipolar.RunAnchors (change allowed)
open Dipolar.StripeFrame (chart pull)
open Dipolar.RunFrame (move)
open scoped Classical
open Filter Topology
open Dipolar.LengthScale (a grows normalization irrational)
open Dipolar.FoldedRotation (wave UniformLaw)
open Dipolar.ExcitationPair (TwoLevels)
namespace Dipolar.SpacingLaw

variable {x : ℕ → Config} {J M d : ℕ → ℝ}

/-- A choice of the two lowest physical costs at each large width.
Arbitrary values at finitely many initial widths do not affect the limit. -/
def Sample (x : ℕ → Config) (J M d : ℕ → ℝ) : Prop :=
  ∀ᶠ w : ℕ in atTop, LinePhase.band false (J w) w ∧ PatternTable.shapes false w (x w) ∧
    TwoLevels (J w) (x w) (M w) (d w)

theorem realize (b : ∀ᶠ w : ℕ in atTop,
    LinePhase.band false (J w) w ∧ PatternTable.shapes false w (x w)) :
    Sample x J (fun w => E w (J w)) gap := by
  filter_upwards [b, grows.eventually (eventually_ge_atTop 500)] with w hw h
  exact ⟨hw.1,hw.2,ExcitationPair.levels h hw.1 hw.2⟩

theorem identify (u : Sample x J M d) :
    ∀ᶠ w in atTop, M w = E w (J w) ∧ d w = gap w ∧
      |a^3/2 * (w:ℝ)^3 * d w - wave (a*w)| ≤ 201/(a*w) := by
  filter_upwards [u, grows.eventually (eventually_ge_atTop 500)] with w hw h
  obtain ⟨l,r⟩ := ExcitationPair.unique hw.2.2 (ExcitationPair.levels h hw.1 hw.2.1)
  refine ⟨l,r,?_⟩
  rw [r,← normalization]
  exact LengthSpacing.estimate h

/-- Weak convergence of the rescaled gap between the first two symmetry
classes to the uniform probability measure on the unit interval. -/
theorem uniform (u : Sample x J M d) (f : ℝ → ℝ) (c : Continuous f) :
    Tendsto (fun N : ℕ =>
      (∑ w ∈ Finset.Icc 3 N, f (a^3/2 * (w:ℝ)^3 * d w)) / ((N:ℝ)-2))
      atTop (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  have e : UniformLaw (fun k => a^3/2 * (↑(k+3:ℕ):ℝ)^3 * d (k+3)) := by
    apply FoldedRotation.perturb (x := 3*a) irrational
    refine (LengthSpacing.convergence.comp (tendsto_add_atTop_nat 3)).congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 3).eventually (identify u)] with k hk
    have h : d (k+3) = gap (k+3) := hk.2.1
    simp only [Function.comp_apply, h, normalization, center, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine (e f c).congr (fun n => ?_)
  rw [← Finset.Ico_succ_right_eq_Icc,Finset.sum_Ico_eq_sum_range,
    show Order.succ (n+2) - 3 = n from rfl]
  simp only [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, Nat.add_comm 3, div_eq_inv_mul]

end Dipolar.SpacingLaw
