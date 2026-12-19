module

public import Thermal.JointPressure
public import Thermal.ExchangeTest
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The two readings of a periodic state

Only two-spin tests need to be compared across temperatures.
An absolutely summable row turns these tests into the full energy
reading, including its continuity and its error from a pinned pattern.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open Thermal.Specification Thermal.Pure Thermal.SquareSignal Thermal.Cuts
open Thermal.ExchangeBox Thermal.Periodic
namespace Thermal.PairReading

def test (i j : Plane) : Test Plane := ⟨fun x => pair x i j,(continuous_sign i).mul (continuous_sign j)⟩
def corr (μ : Law Plane) (i j : Plane) := means μ (test i j)

def localEnergy (P : Pair Plane) (μ : Law Plane) (i : Plane) :=
  -(∑' j, P.K i j * corr μ i j) / 2

def localSignal (μ : Law Plane) (i : Plane) := (∑ z ∈ steps, corr μ i (i-z))/2
def energy (P : Pair Plane) (μ : Law Plane) (H : ℕ) := average (localEnergy P μ) H
def response (μ : Law Plane) (H : ℕ) := average (localSignal μ) H

def invariant (μ : Law Plane) (H : ℕ) :=
  ∀ i j t, corr μ (i + H • t) (j + H • t) = corr μ i j

variable {μ : Law Plane} {H : ℕ} {ε : ℝ} {q : State} {J : ℝ}

theorem reads (i j : Plane) : Mixing.LocalOn {i,j} (test i j) := by
  intro x y h
  change pair x i j = pair y i j
  simp [pair,sign,h i (by simp),h j (by simp)]

theorem bounded (μ : Law Plane) (i j : Plane) : |corr μ i j| ≤ 1 := by
  rw [corr,means,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (1:ℝ)) ?_).trans ?_
  · exact Eventually.of_forall fun x => by
      change ‖pair x i j‖ ≤ (1:ℝ)
      unfold pair sign
      split_ifs <;> norm_num
  · simp

theorem pinned (a : ∀ i, errorAt q i μ ≤ ε) (i j : Plane) :
    |corr μ i j - pair q i j| ≤ 4*ε := by
  let m := (μ : Measure State)
  have u (i) : Integrable (mismatch q i) m :=
    (continuous_mismatch q i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z : Integrable (fun x => pair x i j) m := Mixing.integrable_test μ (test i j)
  change |(∫ x, pair x i j ∂m) - pair q i j| ≤ _
  have t : (∫ _ : State, pair q i j ∂m) = pair q i j := by simp [m]
  rw [← t,← integral_sub z (integrable_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have b := (u i).add (u j)
  refine le_trans (integral_mono (z.sub (integrable_const _)).norm
    (b.const_mul 2) (fun x => ?_)) ?_
  · exact (Real.norm_eq_abs _).le.trans (pair_error q x i j)
  simp only [integral_const_mul,Pi.add_apply,integral_add (u i) (u j)]
  change 2*(errorAt q i μ + errorAt q j μ) ≤ _
  linarith only [a i,a j]

variable (P : Pair Plane)

theorem integrable (i : Plane) (μ : Law Plane) :
    Integrable (row P i) (μ : Measure State) :=
  (continuous_row _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem expected_row (i : Plane) :
    localEnergy P μ i = -(∫ x, row P i x ∂(μ : Measure State)) / 2 := by
  let F := fun (j : Plane) (x : State) => bond P x i j
  let m := (μ : Measure State)
  have e (j : Plane) (x : State) : F j x = P.K i j * test i j x := by
    change P.K i j * sign x i * sign x j = _ * (sign x i * sign x j)
    ring
  have z (j : Plane) : Integrable (F j) m := by
    simp only [funext (e j)]
    exact (Mixing.integrable_test μ (test i j)).const_mul _
  have c : Summable (fun j => ∫ x, ‖F j x‖ ∂m) := by
    simpa only [F,m,bond_norm,integral_const,probReal_univ,one_smul] using! P.finite i
  have a := integral_tsum_of_summable_integral_norm z c
  unfold localEnergy
  change _ = -(∫ x, ∑' j, F j x ∂m)/2
  rw [← a]
  simp only [e,integral_const_mul,corr,means,m]

theorem expected_signal (i : Plane) :
    localSignal μ i = ∫ x, signal x i ∂(μ : Measure State) := by
  unfold signal localSignal
  rw [integral_div,integral_finsetSum steps (f := fun z x => pair x i (i-z))
    (fun z _ => Mixing.integrable_test μ (test i (i-z)))]
  rfl

theorem location {s : ℝ} (hs : ((2:ℕ):ℝ) < s) (a : invariant μ H) :
    Repeats H (localEnergy (WeakLimit.inversePower hs J) μ) := by
  intro i t
  unfold localEnergy
  rw [← (Equiv.addRight (H • t)).tsum_eq]
  simp only [show ∀ j, Equiv.addRight (H • t) j = j + H • t from fun _ => rfl,WeakLimit.inversePower,add_sub_add_right_eq_sub,a i _ t]

theorem exchange (a : invariant μ H) : Repeats H (localSignal μ) := by
  intro i t
  unfold localSignal
  simp only [add_sub_right_comm i (H • t),a i _ t]

end Thermal.PairReading
