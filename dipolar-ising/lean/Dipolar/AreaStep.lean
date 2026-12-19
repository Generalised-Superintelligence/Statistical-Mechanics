module

public import Dipolar.EraseContour

/-!
# One step of the area induction

All inputs at the new cutoff concern geometry, energies, symmetries
and the finite replacement maps. The pressure estimate is taken at
the *previous* cutoff. The new log sums are controlled at every
nearby exchange for which the same maps and bounds are available.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.StaticField Dipolar.MarkInteraction Dipolar.HoleSwap
open Dipolar.EraseContour Dipolar.RestrictedPressure
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.FillingCode

namespace Dipolar.AreaStep

variable {W Λ Ω Γ Ξ : Type*} [Zero W]
variable {m : W → ℝ} {v r : Site → ℝ} {c d M τ B C K L : ℝ} {a : Λ → ℝ}
variable {P R : Family W Λ Ω} {q : Λ} {U : LogSum W}
variable {j k : ℕ} {Q : Finset Site}

structure Step (W : Type*) [Zero W] (Λ Ω : Type*) (m : W → ℝ) (v r : Site → ℝ)
    (R : Family W Λ Ω) (q : Λ) (a : Λ → ℝ) (U : LogSum W)
    (d M B C K L τ : ℝ) (j : ℕ) (Q : Finset Site) where
  Γ : Type
  Ξ : Type
  [finite : Fintype Γ]
  [eq : DecidableEq Γ]
  [same : DecidableEq Ξ]
  G : Model Site Γ
  T : Γ → Site → W
  Y : Site → Γ → ℝ
  s : Γ → Ξ
  n : Ξ → ℕ
  F : Ξ → Finset Site
  system : System G T m v r
  localHull : CutSites.Local G
  layout : Layout G s n K
  length : 0 ≤ τ
  scale : 0 ≤ L
  cost : ∀ g, |G.cost g| ≤ L * size G g
  neutral : HullSource.Neutral G (valid m v r G T) Q (test m T) Y j
  small : ratio K τ < 1
  room : (2+3*mass (v+r))*budget K τ ≤ 1
  surgery : Surgery G T m v r s F n R q a B C d M
  exact : ∀ D ⊆ Q, ∀ f, allowed m v r D f →
    U D f = log (Z G D (StaticField.score G T f))

attribute [local instance] Step.finite Step.eq Step.same

variable (old : Previous P m v r a c) (near : Near P R m v r d)
variable (limit : τ + c*C + 2*M ≤ B) (h : 0 ≤ M)

include old near limit h

theorem bounds (w : Step W Λ Ω m v r R q a U d M B C K L τ j Q) :
    Nonempty (MarkPressure.Bounds w.G w.T m v r Q w.Y j w.s w.n K L τ) :=
  ⟨⟨w.system,w.localHull,w.layout,w.length,w.scale,w.cost,w.neutral,w.small,w.room,
    suppression w.system old near w.surgery limit h⟩⟩

theorem pressure (t : ∀ Q, Nonempty (Step W Λ Ω m v r R q a U d M B C K L τ j Q))
    (period : 0 < k) (sym : EntropySurface.periodic (fun D => U D 0) k) :
    ∃ p : ℝ, close U m v r p (surface j k v r K L τ) := by
  apply RestrictedPressure.bulk _ period sym
  intro Q
  obtain ⟨w⟩ := t Q
  exact ⟨w.Γ,w.Ξ,w.finite,w.eq,w.same,w.G,w.T,w.Y,w.s,w.n,
    bounds old near limit h w,w.exact⟩

end Dipolar.AreaStep
