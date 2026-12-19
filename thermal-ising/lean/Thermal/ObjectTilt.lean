module

public import Thermal.Cavity

/-!
# Comparing log sums at two exchanges

The source is the change in the score of one occupied object.
Only its expectation at the starting point is needed. In particular,
no derivative of the pressure in infinite volume is required.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.HullRows
namespace Thermal.ObjectTilt

variable {I Γ Ω : Type*} [Fintype Γ] {G : Model I Γ} {D : Finset I} {h : Γ → ℝ}

theorem tangent (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) :
    avg G D 0 h ≤ log (Z G D h) - log (Z G D 0) := by
  have e : energy G D h =
      SourceTilt.tilt (energy G D 0) (fun A : ↥(plans G D) => total h A) 1 := by
    ext A
    unfold energy SourceTilt.tilt
    rw [ConditionalCut.split G h,one_mul]
  rw [avg,physical,HullTilt.log_eq,HullTilt.log_eq,e]
  exact SourceTilt.lower ..

variable [DecidableEq I] [DecidableEq Γ]
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B m : ℝ}

theorem lower (u : Dilute G valid η B) (a : valid D 0) (p : 0 ≤ m)
    (b : ∀ g, G.body g ⊆ D → |h g| ≤ (G.body g).card * m) :
    log (Z G D 0) - log (Z G D h) ≤ D.card * (η*m) := by
  have w : HullResponse.dominated G D h (fun _ => m) := by
    intro g c
    rw [sum_const,nsmul_eq_mul]
    exact b g c
  have t := (abs_le.mp (DistributedTest.small u a w (fun _ => p))).1
  rw [sum_const,nsmul_eq_mul] at t
  linarith only [t,tangent G D h]

theorem inclusion (u : Dilute G valid η B) (a : valid D 0) (p : 0 ≤ m)
    (b : ∀ g, G.body g ⊆ D → |h g| ≤ (G.body g).card * m)
    {U : Cavity.Table Ω} (s : Cavity.embeds (plans G D) (score G h) U 0) :
    log (Z G D 0) - Cavity.logSum U ≤ D.card * (η*m) := by
  let V : Cavity.Table (Finset Γ) := ⟨plans G D,score G h⟩
  have r := Cavity.compare (L := V) ⟨∅,HullGas.empty ..⟩ U s
  rw [zero_add] at r
  exact (sub_le_sub_left (show log (Z G D h) ≤ _ from r) _).trans (lower u a p b)

end Thermal.ObjectTilt
