module

public import Dipolar.LocalSpectrum

/-!
# Densities at the first ordinary crossing

Both diagonal orientations are anchored at the left endpoint.
This avoids a symmetry factor. The anchor columns are unrestricted
at width one and odd at width two.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal)
open Dipolar.TiedBackground (widths mid)
open Dipolar.StripeStrip Dipolar.StripShape
open Dipolar.StencilReading (value)
open Dipolar.FirstBand (s)
open Dipolar.LimitEnergy (spinCost)
open Dipolar.GibbsEnergy (config)
open Thermal.StripeSignal (stripe)
open scoped Classical
open Dipolar.OrdinaryTie
open Dipolar.OrdinaryShapes
open Dipolar.OpenHamiltonian (coupling)
open Dipolar.FlipEnergy (link)
open Dipolar.OrdinarySpectrum (diagonal level)
namespace Dipolar.OrdinaryDensity

def permit (w : ℕ) (k : Option Bool) (a : Site) := allowed w a k

def frequency (w : ℕ) (k : Option Bool) : ℝ :=
  if k = none ∨ w = 1 then 1 else 1/2

def activity (w : ℕ) := LocalSpectrum.weight (frequency w) level

private theorem nearby : ∀ x a k i, change x a k i ≠ x i → GridPotential.close a i := by
  intro x a k i v
  have r := different.mp v
  rw [GridPotential.coord]
  cases k with
  | none =>
    simp [sites] at r
    subst i; norm_num
  | some b =>
    simp only [sites,mem_insert,mem_singleton] at r
    rcases r with rfl|rfl
    · norm_num
    cases b <;> norm_num [offset]

theorem shape : LocalFamily.Shape change := by
  refine ⟨fun _ a t => different.mpr (anchor a t),⟨0,?_⟩,?_,fun _ _ _ _ _ => identify⟩
  · intro x a k i v
    simpa [SpinWindow.inside] using (GridPotential.coord ..).mp (nearby x a k i v)
  intro x a k P b h i v
  exact h a i b (nearby x a k i v) v

variable {w : ℕ}

theorem density (v : widths w) (k : Option Bool) :
    BlockCount.density (permit w k) (frequency w k) := by
  cases k with
  | none =>
    rw [show permit w none = (fun _ => True) by ext i; simp [permit,allowed]]
    exact BlockCount.full
  | some b =>
    rcases v with rfl|rfl
    · rw [show permit 1 (some b) = (fun _ => True) by ext i; simp [permit,allowed,across,window]]
      exact BlockCount.full
    have e : permit 2 (some b) = BlockCount.oddColumn := by
      ext a
      simp [permit,allowed,across,window,BlockCount.oddColumn]
    rw [e]
    exact BlockCount.half

theorem listed (v : widths w) :
    LocalSpectrum.ListAt (s 1) (phase w) change (permit w) (frequency w) level spinCost (12/5) := by
  obtain ⟨a,b,u,_⟩ := OrdinarySpectrum.order
  refine ⟨shape,a.le,by linarith,?_,density v,?_,?_,?_⟩
  · intro i
    cases i <;> simp [level,b.le]
  · intro i
    unfold frequency
    split <;> norm_num
  · intro _ _ g _ _ t e
    exact OrdinarySpectrum.exact_cost v g t e
  intro D y g z c
  obtain ⟨a,k,e,f⟩ := classified v g z c.le
  exact ⟨k,a,e,f⟩

theorem sum (w : ℕ) (β : ℝ) :
    activity w β = Real.exp (-(β*spinCost)) +
      (if w = 1 then 2 else 1) * Real.exp (-(β*diagonal)) := by
  unfold activity LocalSpectrum.weight
  rw [Fintype.sum_option,Fintype.sum_bool]
  by_cases h : w = 1 <;> norm_num [frequency,level,h] <;> ring

theorem cancellation (β : ℝ) :
    activity 1 β - activity 2 β = Real.exp (-(β*diagonal)) := by
  rw [sum,sum]
  norm_num
  ring

end Dipolar.OrdinaryDensity
