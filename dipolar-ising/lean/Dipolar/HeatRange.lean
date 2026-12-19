module

public import Dipolar.HeatShell
public import Dipolar.RunFrame

/-!
# The spectral exclusion at every ordinary crossing of index at least sixty
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel
open Dipolar.HeatBalance (time)
open Dipolar.HeatCoefficients (square weight discount)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open scoped Classical
open Dipolar.HeatScheme (gain cost)
open Dipolar.ExactPowers (scale power down)
open Dipolar.LayerPrice (H)
open Dipolar.RunLength (E)
open Dipolar.RunEnergy (U)
open Dipolar.FirstBand (s)
open Dipolar.FiniteChange
open Dipolar.OrdinaryTie (phase)
open Dipolar.RunTransfer (location)
open Dipolar.Stationary (Config)
open Dipolar.ColumnCriterion (Test)
namespace Dipolar.HeatRange

variable {h k n : ℕ}

set_option maxHeartbeats 1200000 in
theorem base : H 67 ≤ 479/100 := by norm_num [H,sum_range_succ]

theorem harmonic (e : 67 ≤ h) :
    H h ≤ 479/100 + ((h:ℝ)-67)/68 := by
  induction h, e using Nat.le_induction with
  | base => norm_num;exact base
  | succ h p ih =>
    rw [LayerPrice.succ,Nat.cast_succ]
    have r : (68:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast (by omega : 68 ≤ h+1)
    linarith only [ih,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<68) r]

theorem short (a : 60 ≤ h) (l : h ≤ 67) :
    8*H h - 387/100 ≤ gain (time 5 h) 11 := by
  linarith only [LayerPrice.mono l,base,HeatBase.first a]

theorem middle (a : 68 ≤ h) (l : h ≤ 95) :
    8*H h - 387/100 ≤ gain (time 5 h) 11 := by
  linarith only [harmonic (by omega : 67 ≤ h),show (h:ℝ) ≤ 95 by exact_mod_cast l,
    HeatBase.second a]

theorem high (a : 96 ≤ h) :
    8*H h - 387/100 ≤ gain (time 5 h) (h/8) := by
  have p : 12 ≤ h/8 := by omega
  have q : 8*(h/8) ≤ h := by omega
  have r : (h:ℝ) ≤ 8 * (↑(h/8:ℕ):ℝ) + 7 := by exact_mod_cast (by omega : h ≤ 8*(h/8)+7)
  linarith only [harmonic (by omega : 67 ≤ h),r,show (12:ℝ) ≤ ↑(h/8:ℕ) by exact_mod_cast p,
    HeatShell.advance (by omega : 68 ≤ h) (by omega : 11 ≤ h/8) q]

theorem test (a : 60 ≤ h) : Test h := by
  by_cases l : h ≤ 95
  · refine HeatScheme.criterion a (N:=11) (by omega) (by decide) ?_
    rcases le_or_gt h 67 with e|e
    · exact short a e
    exact middle (by omega) l
  exact HeatScheme.criterion a (by omega) (by omega) (high (by omega))

def Classification (h : ℕ) :=
    (∀ w, w = h ∨ w = h+1 → RunFrame.spectrum w (s h) (E h (s h))
      (fun n => 0 < n ∧ U w (s h) n ≤ E h (s h))) ∧
    (E (h+1) (s h) < E h (s h) ∧ E h (s h) < 2 * E (h+1) (s h)) ∧
    (∃ u b J f, Coexistence.Curve h false u b J f ∧ location h J) ∧
      FixedExchange.selected h false (h+1)

theorem classify (a : 3 ≤ h) (k : Test h) : Classification h := by
  refine ⟨?_,RunSeparation.order a,ColumnCriterion.thermal (by omega) k⟩
  intro w e
  rw [ColumnCriterion.Test,ColumnCriterion.Cutoff,ColumnCriterion.Cutoff,
    ite_eq_right (by omega : h ≠ 2),ite_eq_right (by omega : h ≠ 2)] at k
  refine RunFrame.realize (RunSeparation.all a e) ?_ (fun _ => Iff.rfl)
  rcases e with rfl|rfl
  · exact k.1
  exact k.2

theorem crossing (a : 60 ≤ h) : Classification h := classify (by omega) (test a)

theorem band (a : 61 ≤ h) {J : ℝ} (u : LinePhase.band false J h) {D : Finset Site}
    {y : Config} (g : Agrees D (phase h) y) (z : y ≠ phase h) :
    E h J ≤ difference J D (phase h) y ∧
      (difference J D (phase h) y = E h J ↔ RunBands.best h y) :=
  ColumnCriterion.ordinary (by omega) u (fun _ => test (by omega)) (test (by omega)) g z

end Dipolar.HeatRange
