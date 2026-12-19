module

public import Dipolar.HeatingFamilies
public import Dipolar.EveryCrossing

/-!
# A nonzero latent heat at each fixed stripe transition
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.UniformDeletion Dipolar.Coexistence
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open Thermal.Crossing (separation separation_bounds)
open scoped Classical
open Dipolar.LatentHeat
open Dipolar.BlockCount (level_of_isolated)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (lengths E)
open Dipolar.RunTransfer (price mult)
open Dipolar.RunActivities (total)
namespace Dipolar.EveryHeat

def barrier (h : ℕ) (t : Bool) :=
  if t then
    if h = 1 then CheckerSelection.cost else StaggeredSelection.barrier (h+1)
  else if h = 1 then OrdinarySpectrum.diagonal else price h

def contrast (h : ℕ) (t : Bool) : ℝ :=
  if t then
    if h = 1 then 1/2 else -(1/↑(h+1:ℕ))
  else if h = 1 then 1 else HeatingFamilies.contrast h

variable {h : ℕ} {t : Bool} {a b : ℝ} {J : ℝ → ℝ} {f : Pattern h t → Laws}

/-- For every fixed width, including both first crossings, a kink in
inverse temperature occurs at fixed exchange. The latent heat has the
specified sign and an exponentially accurate coefficient. -/
theorem corollary (p : 0 < h) (k : Curve h t a b J f) :
    Law h t J f (barrier h t) (contrast h t) := by
  by_cases e : h = 1
  · subst h
    cases t
    · exact HeatingFamilies.first k
    · exact HeatingFamilies.checker k
  have i : 2 ≤ h := by omega
  cases t
  · simpa only [barrier,contrast,e,Bool.false_eq_true,↓reduceIte] using
      HeatingFamilies.from_columns i k (EveryCrossing.test i)
  simpa only [barrier,contrast,e,↓reduceIte] using HeatingFamilies.staggered i k

theorem all (p : 0 < h) (t : Bool) :
    ∃ a b J f, Curve h t a b J f ∧ Law h t J f (barrier h t) (contrast h t) := by
  obtain ⟨a,b,J,f,k⟩ := Coexistence.transition p t
  exact ⟨a,b,J,f,k,corollary p k⟩

theorem sign (p : 0 < h) (t : Bool) :
    (0 < contrast h t ↔ h = 1) ∧ (contrast h t < 0 ↔ 2 ≤ h) := by
  have m : 0 < mult h := by
    rw [mult,RunLength.multiplicity]
    split <;> norm_num
  by_cases e : h = 1
  · subst h
    cases t <;> norm_num [contrast]
  have j : 2 ≤ h := by omega
  have i : contrast h t < 0 := by
    cases t <;> simp only [contrast,HeatingFamilies.contrast,e,Bool.false_eq_true,↓reduceIte]
    · exact neg_neg_of_pos (by positivity)
    exact neg_neg_of_pos (by positivity)
  simp [e,j,i,i.not_gt]

end Dipolar.EveryHeat
