module

public import Thermal.CutAverage
public import Thermal.Allocation

/-!
# One simultaneous pressure allocation for all cuts

An interior code bounds the marginal entropy from above. Conditioning
on all exterior labels gives the complementary lower bound. In both
bounds the same half of the expected cross interaction is charged.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut
open Thermal.HullScore Thermal.CutEntropy Thermal.SharedCode
open Thermal.CutAverage (charge gain)
namespace Thermal.PressureAllocation

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable (G : Model I Γ) (D : Finset I) (b : Γ → ℝ)

def upperCost (A : Finset Γ) :=
  total b (shared G D A) + allowance G D b + remainder G D A + gain G D (outer G D A) / 2

def lowerCost (A : Finset Γ) :=
  log (Z G D 0) - K G D (outer G D A) - remainder G D A + gain G D (outer G D A) / 2

variable {D} {Q : Finset I}

theorem inside (s : D ⊆ Q) :
    entropy G Q D + ∑ i ∈ D, charge G Q i ≤
      log (Z G D 0) + HullGas.expect G Q 0 (upperCost G D b) := by
  have h := SharedCode.upper G Q D b
  rw [CutAverage.allocated]
  change _ + HullGas.expect G Q 0 (fun A => ∑ i ∈ D, site G A i) ≤ _
  have k (A) : ∑ i ∈ D, site G A i =
      score G 0 (inner G D A) + cross G D A / 2 + remainder G D A := cut ..
  have e : upperCost G D b = (fun A => total b (shared G D A) +
      allowance G D b + remainder G D A + gain G D (outer G D A) / 2) := rfl
  simp only [k,e,CutAverage.add,CutAverage.sub,CutAverage.half,CutAverage.constant,
    CutAverage.identity G s] at h ⊢
  linarith only [h]

theorem outside (s : D ⊆ Q) :
    log (Z G D 0) - HullGas.expect G Q 0 (lowerCost G D) =
      entropy G Q Q - entropy G Q (Q \ D) + ∑ i ∈ D, charge G Q i := by
  rw [CutEntropy.exact s,CutAverage.allocated]
  have k (A) : ∑ i ∈ D, site G A i =
      score G 0 (inner G D A) + cross G D A / 2 + remainder G D A := cut ..
  have e : lowerCost G D = (fun A => log (Z G D 0) - K G D (outer G D A) -
      remainder G D A + gain G D (outer G D A) / 2) := rfl
  have d : description G D = (fun A =>
      K G D (outer G D A) - score G 0 (inner G D A) - cross G D A) := rfl
  simp only [k,e,d,CutAverage.add,CutAverage.sub,CutAverage.half,CutAverage.constant,
    CutAverage.identity G s]
  ring

theorem simultaneous (Q : Finset I) (err : Finset I → ℝ)
    (cost : ∀ D ⊆ Q, ∃ b : Γ → ℝ, HullGas.expect G Q 0 (upperCost G D b) ≤ err D ∧
      HullGas.expect G Q 0 (lowerCost G D) ≤ err D) :
    ∃ a : I → ℝ, ∀ D ⊆ Q, |log (Z G D 0) - ∑ i ∈ D, a i| ≤ err D := by
  have h := Allocation.pressure (reads G Q) (pos G Q) (norm G Q) Q (charge G Q)
    (fun D => log (Z G D 0)) err
  have v : ∀ D ⊆ Q, entropy G Q D + ∑ i ∈ D, charge G Q i ≤ log (Z G D 0) + err D := by
    intro D s
    obtain ⟨b,c,_⟩ := cost D s
    exact (inside G b s).trans (add_le_add le_rfl c)
  have r : ∀ D ⊆ Q, log (Z G D 0) - err D ≤
      entropy G Q Q - entropy G Q (Q \ D) + ∑ i ∈ D, charge G Q i := by
    intro D s
    obtain ⟨_,_,c⟩ := cost D s
    rw [← outside G s]
    exact sub_le_sub_left c _
  obtain ⟨a,_,q⟩ := h v r
  exact ⟨a,q⟩

end Thermal.PressureAllocation
