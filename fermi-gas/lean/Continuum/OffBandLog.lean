module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The logarithmic phase on the open frequency interval
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Continuum.OffBandLog

def band := Ioo (-1:ℝ) 1

def ell (p : ℝ) := Real.log ((1+p)/(1-p))

def divided (p q : ℝ) := (ell p - ell q)/(p-q)

theorem measurable_band : MeasurableSet band := measurableSet_Ioo

theorem measurable_ell : Measurable ell := by
  unfold ell
  fun_prop

theorem measurable_divided : Measurable fun pq : ℝ × ℝ => divided pq.1 pq.2 := by
  unfold divided
  exact ((measurable_ell.comp measurable_fst).sub (measurable_ell.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd)

end Continuum.OffBandLog
