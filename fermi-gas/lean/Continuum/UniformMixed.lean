module

public import Continuum.MixedWindow
public import Continuum.SwitchPhase

/-!
# Uniform mixed entropy and variance from real tests alone
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.Band (Window Dom)
open Continuum.Multipliers (Acts)
open Continuum.MixedReduction (Controls Conclusion)
open Continuum.MixedWindow (Cuts mixed)
open scoped Classical
namespace Continuum.UniformMixed

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {δ α a c r : ℝ}

/-- After multiplying by the normalization, a unit cover of the
momentum boundary costs at most L. -/
def Area (Γ : Window E) (c L : ℝ) : Prop :=
  ∃ v : Finset E, |c| * v.card ≤ L ∧ ∀ y ∈ frontier Γ.region, ∃ x ∈ v, dist y x ≤ 1

def Gap (X Y : Window E) (δ : ℝ) : Prop :=
  ∀ x ∈ X.region, ∀ y ∈ Y.region, δ ≤ dist x y

theorem budget {q B L W F N : ℝ} (j : 0 < q) (b : 0 ≤ B)
    (l : 0 ≤ L) (w : 0 ≤ W) (f : 0 ≤ F)
    (n : |c| * N ≤ L) (u : |a| ≤ F) (t : 1 ≤ r) :
    |c| * (2*(2^q*(B*(N*W)))) + |a| * (2+q⁻¹) ≤
      ((2*(2^q*(B*(L*W))) + F*(2+q⁻¹))/Real.log 3) * Real.log (2+r) := by
  have z : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have g : Real.log 3 ≤ Real.log (2+r) := Real.log_le_log (by norm_num) (by linarith)
  have y : |c| * (2*(2^q*(B*(N*W)))) = 2*(2^q*(B*((|c| * N)*W))) := by ring
  rw [y]
  calc
    _ ≤ 2*(2^q*(B*(L*W))) + F*(2+q⁻¹) := by gcongr
    _ = (2*(2^q*(B*(L*W))) + F*(2+q⁻¹))/Real.log 3 * Real.log 3 :=
      (div_mul_cancel₀ _ z.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)

/-- For fixed separation, the constants do not depend on any individual
spatial cut. The estimate holds for arbitrary conditioning sets Z. -/
theorem uniform (D : Window E) (d : 0 < δ) (p : 0 < α)
    {k m A F L : ℝ} (k₀ : 0 < k) (m₀ : 0 ≤ m) (A₀ : 0 ≤ A)
    (f : 0 ≤ F) (l : 0 ≤ L) :
    ∃ η K V : ℝ, 0 < η ∧ 0 ≤ K ∧ 0 ≤ V ∧
    ∀ {X Y Z Γ : Window E} {a c r : ℝ}, Cuts D X Y Z → Gap X Y δ → Area Γ c L →
      |a| ≤ F → 1 ≤ r → Controls (mixed X Y Z Γ) a c r k m A →
      Conclusion (mixed X Y Z Γ) a c r α k η K V := by
  obtain ⟨q,h,e⟩ := MixedReduction.exists_criterion.{u} p
  obtain ⟨B,b,w⟩ := SwitchPhase.common D h.1 h.2 d
  let W := UnitShell.weight D q
  let M := (2*(2^q*(B*(L*W))) + F*(2+q⁻¹))/Real.log 3
  have z : 0 ≤ W := UnitShell.weight_nonneg D
  have B₀ : 0 ≤ M := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have a := h.1
    unfold M
    positivity
  obtain ⟨η,K,V,u,j,g,t⟩ := e k m A M k₀ m₀ A₀ B₀
  refine ⟨η,K,V,u,j,g,?_⟩
  intro X Y Z Γ a c r E₀ G H u₀ s v
  obtain ⟨P,n,o⟩ := H
  obtain ⟨x,T,e₁,e₂,e₃,e₄,e₅,e₆⟩ := w X.region
    (fun _ i => E₀.inside (Or.inl (Or.inl i))) Y.region
    (fun _ i => E₀.inside (Or.inl (Or.inr i))) G
  have y (x : E) (h : x ∈ frontier Γ.region) : ∃ i : P, dist x (i:E) ≤ 1 := by
    obtain ⟨i,e,b⟩ := o x h
    exact ⟨⟨i,e⟩,b⟩
  refine MixedWindow.boundary t E₀ e₁ e₂ e₃ e₄ e₅ e₆ (v := fun i : P => (i:E)) y s ?_ v
  rw [Fintype.card_coe]
  exact budget h.1 b l z f n u₀ s

end Continuum.UniformMixed
