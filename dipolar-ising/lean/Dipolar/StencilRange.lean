module

public import Dipolar.Stencil3
public import Dipolar.Stencil4
public import Dipolar.Stencil5
public import Dipolar.StencilFirst
public import Dipolar.StencilMiddle
public import Dipolar.StencilLast
public import Dipolar.HeatRange

/-!
# All finite changes at the ordinary crossings of indices six through thirty-one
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
namespace Dipolar.StencilRange

variable {h : ℕ}

theorem test (a : 6 ≤ h) (l : h ≤ 31) : Test h := by
  interval_cases h
  · exact StencilFirst.test6
  · exact StencilFirst.test7
  · exact StencilFirst.test8
  · exact StencilFirst.test9
  · exact StencilFirst.test10
  · exact StencilFirst.test11
  · exact StencilFirst.test12
  · exact StencilFirst.test13
  · exact StencilFirst.test14
  · exact StencilFirst.test15
  · exact StencilFirst.test16
  · exact StencilMiddle.test17
  · exact StencilMiddle.test18
  · exact StencilMiddle.test19
  · exact StencilMiddle.test20
  · exact StencilMiddle.test21
  · exact StencilMiddle.test22
  · exact StencilMiddle.test23
  · exact StencilLast.test24
  · exact StencilLast.test25
  · exact StencilLast.test26
  · exact StencilLast.test27
  · exact StencilLast.test28
  · exact StencilLast.test29
  · exact StencilLast.test30
  · exact StencilLast.test31

theorem crossing (a : 6 ≤ h) (l : h ≤ 31) : HeatRange.Classification h :=
  HeatRange.classify (by omega) (test a l)

theorem band (a : 7 ≤ h) (l : h ≤ 31) {J : ℝ} (u : LinePhase.band false J h) {D : Finset Site}
    {y : Config} (g : Agrees D (phase h) y) (z : y ≠ phase h) :
    E h J ≤ difference J D (phase h) y ∧
      (difference J D (phase h) y = E h J ↔ RunBands.best h y) :=
  ColumnCriterion.ordinary (by omega) u (fun _ => test (by omega) (by omega)) (test (by omega) (by omega)) g z

end Dipolar.StencilRange
