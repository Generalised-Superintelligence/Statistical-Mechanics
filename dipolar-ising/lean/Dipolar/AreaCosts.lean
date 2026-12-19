module

public import Dipolar.AreaStep
public import Dipolar.BulkLimit
public import Dipolar.LayerCost
public import Thermal.ObjectTilt

/-!
# Comparing bulk coefficients at nearby exchanges and cutoffs

Fix the old root. Each point of the next strip uses its own finite
model. We compare two points by inserting tilted configurations of
one into the other. Only at the center do we remove the new area layer.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.StaticField Dipolar.HoleSwap Dipolar.AreaStep Dipolar.RestrictedPressure
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.FillingCode
namespace Dipolar.AreaCosts

variable {W Λ Ω : Type*} [Zero W]
variable {m : W → ℝ} {v r : Site → ℝ} {c d M τ B C K L : ℝ} {a : Λ → ℝ}
variable {P R : Family W Λ Ω} {q : Λ} {U : LogSum W}
variable {j k N : ℕ} {Q : Finset Site}

attribute [local instance] Step.finite Step.eq Step.same

variable (w : Step W Λ Ω m v r R q a U d M B C K L τ j Q)

def trim (w : Step W Λ Ω m v r R q a U d M B C K L τ j Q) (N : ℕ) (x : ℝ) :=
  log (LayerCost.shorter w.G Q 0 N) = x

def tilted (w : Step W Λ Ω m v r R q a U d M B C K L τ j Q) (b x : ℝ) :=
  ∃ h : w.Γ → ℝ, (∀ g, w.G.body g ⊆ Q → |h g| ≤ (w.G.body g).card*b) ∧
    log (Z w.G Q h) ≤ x

include w in
theorem zero : U Q 0 = log (Z w.G Q 0) := by
  rw [w.exact _ (Subset.refl _) 0 (StaticField.zero w.system.main
    (MarkInteraction.shorter w.system) m Q)]
  simp [show StaticField.score w.G w.T 0 = 0 by ext; simp [StaticField.score]]

variable (old : Previous P m v r a c) (near : Near P R m v r d)
variable (limit : τ + c*C + 2*M ≤ B) (h : 0 ≤ M)
include old near limit h

theorem layer {x : ℝ} (p : 0 < N) (y : trim w N x) :
    0 ≤ U Q 0 - x ∧ U Q 0 - x ≤ Q.card * (2*LayerCost.toll K τ N) := by
  obtain ⟨t⟩ := bounds old near limit h w
  have z := absent t.system.main (MarkInteraction.shorter t.system) m w.G w.T Q
  have b (g k : w.Γ) (e : w.s g = w.s k) : w.G.body g = w.G.body k := by
    rw [w.surgery.region,w.surgery.region k,e]
  have r := LayerCost.compare w.system z t.erase b t.layout t.small p
    (HullBounds.small (MarkPressure.dilute t))
  unfold trim at y
  rw [zero w,← y]
  exact ⟨sub_nonneg.mpr (log_le_log (LayerCost.base ..) (LayerCost.le ..)),(abs_le.mp r).2⟩

theorem tilt {b x : ℝ} (p : 0 ≤ b) (y : tilted w b x) :
    U Q 0 - x ≤ Q.card * (budget K τ * b) := by
  obtain ⟨t⟩ := bounds old near limit h w
  have z := absent t.system.main (MarkInteraction.shorter t.system) m w.G w.T Q
  obtain ⟨f,r,g⟩ := y
  rw [zero w]
  exact (sub_le_sub_left g _).trans (ObjectTilt.lower (MarkPressure.dilute t) z p r)

end Dipolar.AreaCosts
