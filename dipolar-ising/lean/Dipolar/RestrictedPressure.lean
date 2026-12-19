module

public import Dipolar.MarkPressure

/-!
# From single-contour suppression to one pressure for all regions

Pressure is measured relative to the reference configuration.
The finite model must give the same partition sum for every
admissible table, including tables left after changing a hole label.
Neither an infinite-volume limit nor its differentiability is assumed.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.StaticField Dipolar.MarkPressure
open Thermal Thermal.Hulls Thermal.HullGas Thermal.FillingCode

namespace Dipolar.RestrictedPressure

abbrev LogSum (W : Type*) := Finset Site → (Site → W → ℝ) → ℝ

variable {W : Type*} [Zero W]
variable {m : W → ℝ} {v r : Site → ℝ} {P : LogSum W}
variable {K L τ : ℝ} {j k : ℕ}

def surface (j k : ℕ) (v r : Site → ℝ) (K L τ : ℝ) :=
  let C := price j v r K L τ
  response j v r K τ + (C + 4*k*(2*budget K τ + 4*C))

def realized (P : LogSum W) (m : W → ℝ) (v r : Site → ℝ) (K L τ : ℝ) (j : ℕ) :=
  ∀ Q : Finset Site, ∃ (Γ Λ : Type) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (_ : DecidableEq Λ) (G : Model Site Γ) (T : Γ → Site → W)
      (Y : Site → Γ → ℝ) (s : Γ → Λ) (n : Λ → ℕ),
    Nonempty (Bounds G T m v r Q Y j s n K L τ) ∧
      ∀ D ⊆ Q, ∀ f, allowed m v r D f →
        P D f = log (Z G D (StaticField.score G T f))

def close (P : LogSum W) (m : W → ℝ) (v r : Site → ℝ) (p c : ℝ) :=
  ∀ D f, allowed m v r D f → |P D f - D.card*p| ≤ c*perimeter D

variable (h : realized P m v r K L τ j)
include h

theorem fit : EntropySurface.fits (fun D => P D 0) (price j v r K L τ) := by
  intro Q
  obtain ⟨Γ,Λ,d,a,b,G,T,Y,s,n,⟨u⟩,e⟩ := h Q
  obtain ⟨z,p⟩ := MarkPressure.fit u
  refine ⟨z,fun D c => ?_⟩
  have o := StaticField.zero u.system.main (MarkInteraction.shorter u.system) m D
  dsimp only
  rw [e D c 0 o,show StaticField.score G T 0 = 0 by ext; simp [StaticField.score]]
  exact p _ c

theorem field (D : Finset Site) (f : Site → W → ℝ) (t : allowed m v r D f) :
    |P D f - P D 0| ≤ response j v r K τ * perimeter D := by
  obtain ⟨Γ,Λ,d,a,b,G,T,Y,s,n,⟨u⟩,e⟩ := h D
  have o := StaticField.zero u.system.main (MarkInteraction.shorter u.system) m D
  rw [e D (Subset.refl _) f t,e D (Subset.refl _) 0 o,
    show StaticField.score G T 0 = 0 by ext; simp [StaticField.score]]
  exact MarkPressure.field u (Subset.refl _) ⟨f,t,fun _ _ => rfl⟩

theorem site (i : Site) : |P {i} 0| ≤ 2*budget K τ := by
  obtain ⟨Γ,Λ,d,a,b,G,T,Y,s,n,⟨u⟩,e⟩ := h {i}
  have o := StaticField.zero u.system.main (MarkInteraction.shorter u.system) m {i}
  rw [e _ (Subset.refl _) 0 o,
    show StaticField.score G T 0 = 0 by ext; simp [StaticField.score]]
  exact MarkPressure.site u i

theorem bulk (p : 0 < k) (per : EntropySurface.periodic (fun D => P D 0) k) :
    ∃ q : ℝ, close P m v r q (surface j k v r K L τ) := by
  obtain ⟨Γ,Λ,d,a,b,G,T,Y,s,n,⟨u⟩,_⟩ := h ∅
  obtain ⟨q,g⟩ := EntropySurface.bulk p per (fit h) (nn u) (site h)
  refine ⟨q,fun D f t => ?_⟩
  simp only [surface,add_mul (response ..)]
  exact (abs_sub_le _ (P D 0) _).trans (add_le_add (field h D f t) (g D))

end Dipolar.RestrictedPressure
