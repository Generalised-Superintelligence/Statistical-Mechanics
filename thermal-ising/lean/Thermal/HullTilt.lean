module

public import Thermal.HullRows

/-!
# Turning on a spatially varying source

Both the log partition function and its derivative are controlled by
the linear term at zero and an error proportional to the squared norm
of the source. The interpolation stays in the prescribed family.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds
open Thermal.HullTests Thermal.HullRows Thermal.SourceTilt
namespace Thermal.HullTilt

variable {I Γ : Type*} [Fintype Γ] (G : Model I Γ) (D : Finset I)
variable (h : Γ → ℝ) (s : I → ℝ) (X : I → Γ → ℝ)

def input := combine D s X

def linear := ∑ i ∈ D, s i * avg G D h (X i)

def cost (η : ℝ) := 3*η * ∑ i ∈ D, (s i)^2

theorem along (t : ℝ) :
    energy G D (shift h (input D s X) t) =
    tilt (energy G D h) (SourceCost.pairing (fun i : D => s i) (onSet G D D X)) t := by
  rw [← combination]
  exact funext fun A => affine G h (input D s X) t A

theorem at_zero :
    mean (energy G D h) (SourceCost.pairing (fun i : D => s i) (onSet G D D X)) =
      linear G D h s X := by
  rw [← combination,linear,← expected,avg,physical]
  rfl

theorem log_eq : log (Z G D h) = logSum (energy G D h) := by
  rw [raw]; rfl

theorem small {u : ℝ} (b : ∀ i ∈ D, |s i| ≤ u) :
    |linear G D h s X| ≤ u * ∑ i ∈ D, |avg G D h (X i)| := by
  unfold linear
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i m => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (b i m) (abs_nonneg _)

variable [DecidableEq I] [DecidableEq Γ] {G D h}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ} {s X}

theorem curvature (u : Dilute G valid η B) (obs : localTest G X)
    (w : ∀ t ∈ Set.Ioo (0:ℝ) 1, valid D (shift h (input D s X) t)) (t : ℝ)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let f := SourceCost.pairing (fun i : D => s i) (onSet G D D X)
    cov (tilt (energy G D h) f t) f f ≤ cost D s η := by
  have r := HullRows.rows u (w t ht) obs D
  rw [along] at r
  have e := SourceCost.bound _ (fun i : D => s i) _ r
  unfold cost
  rw [← sum_attach D]
  exact e

theorem partition (u : Dilute G valid η B) (obs : localTest G X)
    (w : ∀ t ∈ Set.Ioo (0:ℝ) 1, valid D (shift h (input D s X) t)) :
    let d := log (Z G D (shift h (input D s X) 1)) - log (Z G D h)
    linear G D h s X ≤ d ∧ d ≤ linear G D h s X + cost D s η / 2 := by
  dsimp only
  rw [log_eq,log_eq,along,← at_zero]
  exact ⟨lower ..,upper _ _ _ (curvature u obs w)⟩

theorem gain (u : Dilute G valid η B) (obs : localTest G X)
    (w : ∀ t ∈ Set.Ioo (0:ℝ) 1, valid D (shift h (input D s X) t)) :
    avg G D (shift h (input D s X) 1) (input D s X) ≤ linear G D h s X + cost D s η := by
  obtain ⟨t,ht,r⟩ := HullResponse.between G D h (input D s X) (input D s X)
  have e : (fun k => h k + input D s X k) = shift h (input D s X) 1 :=
    funext fun k => by simp [shift]
  rw [e, HullResponse.identity] at r
  have m : avg G D h (input D s X) = linear G D h s X := expected ..
  rw [m] at r
  refine sub_le_iff_le_add'.mp (r.le.trans ?_)
  change cov (energy G D (shift h (input D s X) t))
    (fun A : ↥(plans G D) => total (combine D s X) A)
    (fun A : ↥(plans G D) => total (combine D s X) A) ≤ _
  rw [along,combination]
  exact curvature u obs w t ht

end Thermal.HullTilt
