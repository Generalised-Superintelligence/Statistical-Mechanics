module

public import Thermal.PairReading

/-!
# Continuity and pinning error of the pressure slopes

The background-energy estimate only needs absolute summability.
Pass through the period average after bounding each row.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology
open Thermal.Pure Thermal.SquareSignal Thermal.Cuts Thermal.PairReading
open Thermal.ExchangeBox Thermal.ExchangeTest
open Thermal.Specification (Pair errorAt)
open Thermal.WeakLimit (inversePower)
namespace Thermal.EnergyProfile

variable {μ : Law Plane} {H : ℕ} {ε : ℝ} {q : State} {J : ℝ}

def reference (P : Pair Plane) (q : State) (H : ℕ) :=
  ExchangeBox.average (fun i => -(Specification.row P i q)/2) H

theorem bond_bound (μ : Law Plane) (P : Pair Plane) (i j : Plane) :
    ‖P.K i j * corr μ i j‖ ≤ |P.K i j| := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (PairReading.bounded ..)

theorem finite (μ : Law Plane) (P : Pair Plane) (i : Plane) :
    Summable (fun j => P.K i j * corr μ i j) :=
  (P.finite i).of_norm_bounded (bond_bound μ P i)

def strength (s J : ℝ) := ∑' z, |Grid.physical 2 s J z|

variable {s : ℝ} (hs : ((2:ℕ):ℝ) < s)

theorem sum (J : ℝ) (i : Plane) :
    (∑' j, |(inversePower hs J).K i j|) = strength s J :=
  (Equiv.subLeft i).tsum_eq (fun z => |Grid.physical 2 s J z|)

theorem row_error (a : ∀ i, errorAt q i μ ≤ ε) (J : ℝ) (i : Plane) :
    |localEnergy (inversePower hs J) μ i - (-(Specification.row (inversePower hs J) i q)/2)| ≤ 2 * strength s J * ε := by
  rw [localEnergy,← sub_div,neg_sub_neg,abs_div,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2),Specification.row,
    ← (finite μ (inversePower hs J) i).tsum_sub (Specification.summable_bond _ _ _)]
  have s := (finite μ (inversePower hs J) i).sub (Specification.summable_bond (inversePower hs J) q i)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm s.norm).trans ?_
  have m := ((inversePower hs J).finite i).mul_right (4*ε)
  refine le_trans (s.norm.tsum_le_tsum (fun j => ?_) m) ?_
  · rw [Real.norm_eq_abs,Specification.bond,mul_assoc,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (pinned a i j) (abs_nonneg _)
  · rw [tsum_mul_right,sum hs]
    exact le_of_eq (by ring)

theorem signal_error (a : ∀ i, errorAt q i μ ≤ ε) (i : Plane) :
    |localSignal μ i - signal q i| ≤ 8*ε := by
  rw [localSignal,signal,← sub_div,← sum_sub_distrib,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun z _ => pinned a i (i-z)).trans ?_)
  rw [sum_const,four,nsmul_eq_mul]
  exact le_of_eq (by norm_num; ring)

theorem compare (p : 0 < H) {f g : Plane → ℝ} (a : ∀ i, |f i - g i| ≤ ε) :
    |ExchangeBox.average f H - ExchangeBox.average g H| ≤ ε := by
  have n : 0 < (Fintype.card (Grid.Box 2 H) : ℝ) := by rw [Grid.count]; positivity
  rw [ExchangeBox.average,ExchangeBox.average,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos n,div_le_iff₀ n]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => a (Grid.loc i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem pinned_energy (a : ∀ i, errorAt q i μ ≤ ε) (p : 0 < H) (J : ℝ) :
    |energy (inversePower hs J) μ H - reference (inversePower hs J) q H| ≤ 2 * strength s J * ε :=
  compare p (row_error hs a J)

theorem pinned_response (a : ∀ i, errorAt q i μ ≤ ε) (p : 0 < H) :
    |response μ H - ExchangeBox.average (signal q) H| ≤ 8*ε := compare p (signal_error a)

variable {ν : ℝ → Law Plane} {b : ℝ}
variable (u : ∀ i j, ContinuousAt (fun x => corr (ν x) i j) b)
include u

theorem row_continuous (P : Pair Plane) (i : Plane) :
    ContinuousAt (fun x => localEnergy P (ν x) i) b := by
  have z : Tendsto (fun x => ∑' j, P.K i j * corr (ν x) i j)
      (𝓝 b) (𝓝 (∑' j, P.K i j * corr (ν b) i j)) :=
    tendsto_tsum_of_dominated_convergence (P.finite i)
      (fun j => ((u i j).tendsto.const_mul _)) (Eventually.of_forall fun x => bond_bound _ P i)
  exact z.neg.div_const _

theorem energy_continuous (P : Pair Plane) (H : ℕ) :
    ContinuousAt (fun x => energy P (ν x) H) b := by
  unfold energy ExchangeBox.average
  exact (tendsto_finsetSum _ fun i _ => (row_continuous u P _).tendsto).div_const _

theorem response_continuous (H : ℕ) :
    ContinuousAt (fun x => response (ν x) H) b := by
  unfold response ExchangeBox.average localSignal
  exact (tendsto_finsetSum _ fun i _ =>
    (tendsto_finsetSum _ fun _ _ => (u _ _).tendsto).div_const _).div_const _

end Thermal.EnergyProfile
