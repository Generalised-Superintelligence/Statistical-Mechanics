module

public import Lattice.ChargeLimitFunctional
public import Lattice.TraceLimitEntropy
public import Lattice.LayerSequence

/-! Nonnegative limiting atom tests on tied occupation layers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped Classical
open Lattice.Symbol Lattice.LayerTransfer Lattice.LocalRule Lattice.OrderCost
namespace Lattice.ChargeComparison

variable {d : Type*} [Fintype d]

/-- The test condition is needed only on finite subsets of the zero layer. -/
def Tested {S : Set (UnitAddTorus d)} (m : MeasurableSet S) : Prop :=
  ∀ (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)), (∀ x ∈ E, φ x = 0) →
    ∃ A : ℕ → Finset (d → ℤ), InsertionLimit.Matches A {x | φ x < 0} ∧
      (∀ n, Disjoint (A n) E) ∧
      LayerSequence.AtomLimits (fun n => ChargeLimit.functional (Symbol.sea m) (A n) E)

variable [LinearOrder d]

theorem background_translate (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ))
    (z x : d → ℤ) :
    TiedLayer.background φ (TiedLayer.frame E z) (z+x) = TiedLayer.background φ E x := by
  ext i
  simp only [TiedLayer.background,view,Set.mem_union,Set.mem_ofPred_eq,past,mem_filter,
    TiedLayer.mem_frame,rooted]
  rw [show z+x+i-z = x+i by abel]

theorem charge_translate (γ : Set (d → ℤ) → ℝ) (φ : (d → ℤ) →+ ℝ)
    (E : Finset (d → ℤ)) (z : d → ℤ) :
    TiedLayer.charge γ φ (TiedLayer.frame E z) = TiedLayer.charge γ φ E := by
  unfold TiedLayer.charge TiedLayer.frame
  rw [Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg γ (background_translate φ E z x)

/-- Translating a finite tied layer by one of its points moves it
to the zero layer without affecting its charge or cardinality. -/
theorem zero_layer {φ : (d → ℤ) →+ ℝ} {E : Finset (d → ℤ)} {c : ℝ}
    (level : ∀ x ∈ E, φ x = c) (hne : E.Nonempty) :
    ∃ F : Finset (d → ℤ), (∀ x ∈ F, φ x = 0) ∧ F.card = E.card ∧
      ∀ γ : Set (d → ℤ) → ℝ, TiedLayer.charge γ φ F = TiedLayer.charge γ φ E := by
  obtain ⟨z,hz⟩ := hne
  refine ⟨TiedLayer.frame E (-z),?_,?_,fun γ => charge_translate γ φ E (-z)⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [map_add,map_neg,level _ hz,level _ hy,neg_add_cancel]
  · exact Finset.card_image_of_injective E (fun _ _ h => add_left_cancel h)

#print axioms charge_translate
#print axioms zero_layer

end Lattice.ChargeComparison
