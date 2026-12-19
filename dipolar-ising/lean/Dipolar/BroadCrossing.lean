module

public import Dipolar.MiddleRange
public import Dipolar.StencilRange

/-!
# The classification and the leading shift at every crossing above the first five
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
namespace Dipolar.BroadCrossing

variable {h : ℕ}

theorem test (a : 6 ≤ h) : Test h := by
  rcases le_or_gt h 31 with e|e
  · exact StencilRange.test a e
  rcases le_or_gt h 59 with p|p
  · exact MiddleRange.test (by omega) p
  exact HeatRange.test (by omega)

theorem crossing (a : 6 ≤ h) : HeatRange.Classification h :=
  HeatRange.classify (by omega) (test a)

theorem band (a : 7 ≤ h) {J : ℝ} (u : LinePhase.band false J h) {D : Finset Site}
    {y : Config} (g : Agrees D (phase h) y) (z : y ≠ phase h) :
    E h J ≤ difference J D (phase h) y ∧
      (difference J D (phase h) y = E h J ↔ RunBands.best h y) :=
  ColumnCriterion.ordinary (by omega) u (fun _ => test (by omega)) (test (by omega)) g z

end Dipolar.BroadCrossing
