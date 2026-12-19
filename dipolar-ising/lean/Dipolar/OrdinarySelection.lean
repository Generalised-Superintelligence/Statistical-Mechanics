module

public import Dipolar.StripeFrame

/-!
# Both widths, both orientations and all translates

The density for each diagonal orientation is one in width one
and one half in width two. The two orientations are distinct.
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
open Dipolar.OrdinarySpectrum (level)
open Dipolar.OrdinaryDensity (permit)
open Dipolar.StripeFrame (pull chart)
open Dipolar.GibbsStability (exchange)
namespace Dipolar.OrdinarySelection

def move (w : ℕ) (f : Site ≃ Site) (i : Site) (k : Option Bool) :=
  pull f (change (phase w) (f i) k)

variable {w : ℕ} {f : Site ≃ Site} {D : Finset Site} {x y : Config}

theorem unique {i j : Site} {k l : Option Bool} (p : move w f i k = move w f j l) :
    i = j ∧ k = l := by
  have e := congrArg (pull f.symm) p
  unfold move at e
  have z (u : Config) : pull f.symm (pull f u) = u := StripeFrame.cancel f.symm u
  rw [z,z] at e
  obtain ⟨u,v⟩ := identify e
  exact ⟨f.injective u,v⟩

theorem list (b : widths w) (v : Bool) (a : Site)
    (g : Agrees D (pull (chart v a) (phase w)) y) (z : y ≠ pull (chart v a) (phase w)) :
    difference (s 1) D (pull (chart v a) (phase w)) y ≤ 12/5 ↔
      ∃ i k, permit w k (chart v a i) ∧ y = move w (chart v a) i k ∧
        difference (s 1) D (pull (chart v a) (phase w)) y = level k := by
  rw [StripeFrame.cost]
  have l := OrdinarySpectrum.spectrum b (StripeFrame.push _ g) (StripeFrame.different _ z)
  rw [l]
  constructor
  · rintro ⟨i,k,p,e,t⟩
    obtain ⟨j,rfl⟩ := (chart v a).surjective i
    exact ⟨j,k,p,(StripeFrame.cancel _ _).symm.trans (congrArg (pull _) e),t⟩
  rintro ⟨i,k,p,rfl,t⟩
  exact ⟨_,k,p,StripeFrame.cancel (chart v a).symm _,t⟩

theorem theorem_three :
    spinCost = -4*EdgeInterpolation.base ∧
    (∀ w, widths w → ∀ x, PatternTable.shapes false w x →
      ∃ v a, x = pull (chart v a) (phase w) ∧
      (∀ k, BlockCount.density (permit w k ∘ chart v a) (OrdinaryDensity.frequency w k)) ∧
      (∀ i j k l, move w (chart v a) i k = move w (chart v a) j l → i = j ∧ k = l) ∧
      ∀ D y, Agrees D x y → y ≠ x →
        (difference (s 1) D x y ≤ 12/5 ↔
          ∃ i k, permit w k (chart v a i) ∧ y = move w (chart v a) i k ∧
            difference (s 1) D x y = level k)) ∧
    (∃ a B J f, Coexistence.Curve 1 false a B J f ∧
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in Filter.atTop,
        |Real.exp (β*(2*spinCost-√2)) * (β*(J β⁻¹ - exchange false 1)) - 1| ≤
          C * Real.exp (-(β*r))) ∧
    FixedExchange.selected 1 false 1 := by
  obtain ⟨a,B,J,f,p,l,_⟩ := OrdinaryShift.transition
  refine ⟨by rw [← LimitEnergy.reference,Plateau.matching],?_,
    ⟨a,B,J,f,p,l⟩,OrdinaryShift.selected⟩
  intro w b x u
  obtain ⟨v,a,rfl⟩ := StripeFrame.frame u
  exact ⟨v,a,rfl,fun k => StripeFrame.frequency (OrdinaryDensity.density b k) v a,
    fun _ _ _ _ => unique,fun _ _ => list b v a⟩

end Dipolar.OrdinarySelection
