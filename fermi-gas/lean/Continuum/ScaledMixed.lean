module

public import Continuum.UniformMixed
public import Continuum.PatchCover

/-!
# A boundary-order reduction for every positive Rényi index
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical NNReal Pointwise
open Continuum.Band (Window Dom kernel)
open Continuum.MixedReduction (Controls Conclusion)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.UniformMixed (Area Gap)
namespace Continuum.ScaledMixed

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D Γ : Window E) {n : ℕ} {δ q α r : ℝ}

def scale (r : ℝ) : Window E :=
  ⟨r • Γ.region,Γ.measurable.const_smul₀ r,Γ.bounded.smul₀ r⟩

theorem frontier_eq (p : 0 < r) :
    frontier (scale Γ r).region = r • frontier Γ.region :=
  ((Homeomorph.smulOfNeZero r p.ne' : E ≃ₜ E).image_frontier Γ.region).symm

theorem cover (b : PatchCover.Local n (frontier Γ.region)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 1 ≤ r → Area (scale Γ r) (r^n)⁻¹ L := by
  have k := Γ.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨L,l,t⟩ := PatchCover.compact k b
  refine ⟨L,l,?_⟩
  intro r s
  have p : 0 < r := zero_lt_one.trans_le s
  obtain ⟨v,d,e⟩ := t r s
  refine ⟨v,?_,?_⟩
  · rw [abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact d
  intro y a
  rw [frontier_eq Γ p] at a
  obtain ⟨x,g,rfl⟩ := mem_smul_set.mp a
  exact e _ g

/-- Set n to d-1 for a Lipschitz boundary. There is no perimeter
hypothesis on the spatial cuts in this reduction. Such a hypothesis
can enter through the real-test estimate. -/
theorem reduction (b : PatchCover.Local n (frontier Γ.region))
    (d : 0 < δ) (p : 0 < α) {k m A F : ℝ}
    (k₀ : 0 < k) (m₀ : 0 ≤ m) (A₀ : 0 ≤ A) (f : 0 ≤ F) :
    ∃ η K V : ℝ, 0 < η ∧ 0 ≤ K ∧ 0 ≤ V ∧
    ∀ {X Y Z : Window E} {a r : ℝ}, Cuts D X Y Z → Gap X Y δ → |a| ≤ F → 1 ≤ r →
      Controls (mixed X Y Z (scale Γ r)) a (r^n)⁻¹ r k m A →
      Conclusion (mixed X Y Z (scale Γ r)) a (r^n)⁻¹ r α k η K V := by
  obtain ⟨L,l,h⟩ := cover Γ b
  obtain ⟨η,K,V,z,u,w,t⟩ := UniformMixed.uniform D d p k₀ m₀ A₀ f l
  exact ⟨η,K,V,z,u,w,fun c g y s => t c g (h _ s) y s⟩

/-- The same phase works at every scale. Its commutator has an actual
rank-one expansion with q-power cost of boundary order. -/
theorem commutator (b : PatchCover.Local n (frontier Γ.region))
    (d : 0 < δ) (p : 0 < q) (t : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ⊆ D.region, ∀ Y ⊆ D.region,
      (∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) →
      ∃ (f : E → ℂ) (T : Dom D →L[ℂ] Dom D), Measurable f ∧
        (∀ x, ‖f x‖ = 1) ∧ (∀ x ∈ X, f x = 1) ∧ (∀ y ∈ Y, f y = -1) ∧
        Multipliers.Acts T f ∧ Mixer.UnitaryMap T ∧
        ∀ r : ℝ, 1 ≤ r → RankBound.Cost (PhaseDefect.comm T (kernel D (scale Γ r))) q (C*r^n) := by
  obtain ⟨L,l,e⟩ := cover Γ b
  obtain ⟨B,g,w⟩ := SwitchPhase.common D p t d
  have v : 0 ≤ UnitShell.weight D q := UnitShell.weight_nonneg D
  refine ⟨B*(L*UnitShell.weight D q),by positivity,?_⟩
  intro X x Y y k
  obtain ⟨f,T,h,m,z,i,j,c⟩ := w X x Y y k
  refine ⟨f,T,m,z,i,j,h,Multipliers.unitary h m z,?_⟩
  intro r s
  obtain ⟨P,a,o⟩ := e r s
  have u : 0 < r := zero_lt_one.trans_le s
  rw [abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)] at a
  have h₁ (x : E) (h : x ∈ frontier (scale Γ r).region) : ∃ i : P, dist x (i:E) ≤ 1 := by
    obtain ⟨i,b,c⟩ := o x h
    exact ⟨⟨i,b⟩,c⟩
  refine RankBound.mono (c (scale Γ r) (v := fun i : P => (i:E)) h₁) ?_
  rw [Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a v) g).trans (by
    apply le_of_eq
    ring)

end Continuum.ScaledMixed
