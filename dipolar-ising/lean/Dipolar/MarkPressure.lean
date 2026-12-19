module

public import Dipolar.ShapePrice

/-!
# Uniform surface pressure from the estimate on unfilled contours

The finite comparison catalogue may depend on the region. Its
pressures are relative to the empty configuration, and the same
external tables are meaningful for any choice of background.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.StaticField Dipolar.MarkInteraction Dipolar.HullSource Dipolar.ShapePrice
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.FillingCode

namespace Dipolar.MarkPressure

variable {W Γ Λ : Type*} [Zero W] [DecidableEq Λ] [Fintype Γ] [DecidableEq Γ]
variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ} {v r : Site → ℝ}
variable {D Q : Finset Site} {h : Γ → ℝ} {Y : Site → Γ → ℝ}
variable {s : Γ → Λ} {n : Λ → ℕ} {K L τ : ℝ} {j : ℕ}

def response (j : ℕ) (v r : Site → ℝ) (K τ : ℝ) := TwoMoments.coeff j v r (budget K τ)

def price (j : ℕ) (v r : Site → ℝ) (K L τ : ℝ) :=
  let e := budget K τ
  let c := response j v r K τ
  HullSurface.bound e c (ShapePrice.cost K L τ c (mass (v+r)))

structure Bounds (G : Model Site Γ) (T : Γ → Site → W) (m : W → ℝ) (v r : Site → ℝ)
    (Q : Finset Site) (Y : Site → Γ → ℝ) (j : ℕ) (s : Γ → Λ) (n : Λ → ℕ) (K L τ : ℝ) where
  system : System G T m v r
  localHull : CutSites.Local G
  layout : Layout G s n K
  length : 0 ≤ τ
  scale : 0 ≤ L
  cost : ∀ g, |G.cost g| ≤ L * size G g
  neutral : Neutral G (valid m v r G T) Q (test m T) Y j
  small : ratio K τ < 1
  room : (2+3*mass (v+r))*budget K τ ≤ 1
  erase : Suppressed G T m v r s n τ

variable (u : Bounds G T m v r Q Y j s n K L τ)
include u

theorem positive : 0 ≤ budget K τ := nonnegative u.layout.base u.small

theorem dilute : Dilute G (valid m v r G T) (budget K τ) (mass (v+r)) :=
  MarkInteraction.dilute u.system (positive u) u.room (frequency u.layout u.small u.erase)

theorem row : 0 ≤ response j v r K τ :=
  TwoMoments.positive (channels u.system) (positive u) j

theorem charge : 0 ≤ ShapePrice.cost K L τ (response j v r K τ) (mass (v+r)) := by
  have g := BoundaryBudget.positive (TwoMoments.total (channels u.system))
  have e := positive u
  have c := row u
  have t := u.length
  have a := u.scale
  unfold ShapePrice.cost HullSurface.rate
  positivity

theorem nn : 0 ≤ price j v r K L τ := by
  have e := positive u
  have c := row u
  have a := charge u
  simp only [price,HullSurface.bound,HullSurface.rate]
  positivity

theorem site (i : Site) : |log (Z G {i} 0)| ≤ 2*budget K τ := by
  have a := PressureRemoval.site (dilute u)
    (absent u.system.main (shorter u.system) m G T {i}) i
  rw [abs_of_nonneg (ContourPressure.nonneg ..)]
  simpa only [erase_singleton,ContourPressure.empty,sub_zero] using a

theorem fit : ∃ f : Site → ℝ, ∀ D ⊆ Q,
    |log (Z G D 0) - ∑ i ∈ D, f i| ≤ price j v r K L τ * perimeter D :=
  HullSurface.simultaneous u.localHull (dilute u) (absent u.system.main (shorter u.system) m G T Q)
    (row u) (HoleField.source u.system (dilute u) u.neutral) (charge u)
    (ShapePrice.code u.system u.layout u.small u.length u.scale (row u) u.cost u.erase Q)

theorem field (b : D ⊆ Q) (a : valid m v r G T D h) :
    |log (Z G D h) - log (Z G D 0)| ≤ response j v r K τ * perimeter D :=
  (HoleField.field u.system (dilute u) u.neutral b a).1

end Dipolar.MarkPressure
