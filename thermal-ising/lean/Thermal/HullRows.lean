module

public import Thermal.HullTests

/-!
# Absolute covariance row sums for the physical configurations

The sites used for the test need not lie in the domain. At each
vacant site every additive reading is zero. Signs of covariances
are unrestricted.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.HullResponse
open Thermal.HullTests Thermal.SourceTilt
namespace Thermal.HullRows

variable {I Γ : Type*} [Fintype Γ]

def energy (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) (A : ↥(plans G D)) :=
  score G h A

def value (G : Model I Γ) (D : Finset I) (X : I → Γ → ℝ) (i : I)
    (A : ↥(plans G D)) := total (X i) A

def onSet (G : Model I Γ) (D S : Finset I) (X : I → Γ → ℝ) (i : S) := value G D X i

theorem combination (G : Model I Γ) (D S : Finset I) (a : I → ℝ) (X : I → Γ → ℝ) :
    (fun A : ↥(plans G D) => total (combine S a X) A) =
    SourceCost.pairing (fun i : S => a i) (onSet G D S X) := by
  ext A
  rw [HullTests.value]
  exact (sum_attach S (fun i => a i * total (X i) A)).symm

variable [DecidableEq I] [DecidableEq Γ] {G : Model I Γ} {D : Finset I}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ} {h : Γ → ℝ} {X Y : I → Γ → ℝ}

theorem row (u : Dilute G valid η B) (w : valid D h)
    (a : localTest G X) (b : localTest G Y) (S : Finset I) (i : I) :
    ∑ j : S, |cov (energy G D h) (value G D X i) (value G D Y j)| ≤ 3 * η := by
  let r := fun j => direction (cov (energy G D h) (value G D X i) (value G D Y j))
  have c (j : I) : (0:ℝ) ≤ if j = i then 1 else 0 := by split <;> norm_num
  have d := Influence.susceptibility u w (support b S (a := r) (fun _ => HullTests.unit _))
    (point a D i) c
  have g : (∑ j ∈ D, if j = i then (1:ℝ) else 0) ≤ 1 := by
    simp; split <;> norm_num
  have t := d.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) u.rare) g)
  rw [identity,combination G D S r Y,SourceCost.symmetric,SourceCost.combine] at t
  refine le_trans ?_ ((le_abs_self _).trans t)
  apply sum_le_sum
  intro j _
  rw [SourceCost.symmetric _ (onSet G D S Y j)]
  exact (signed _).symm.le

theorem rows (u : Dilute G valid η B) (w : valid D h)
    (a : localTest G X) (S : Finset I) :
    SourceCost.rows (energy G D h) (onSet G D S X) (3*η) :=
  fun i => row u w a a S i

end Thermal.HullRows
