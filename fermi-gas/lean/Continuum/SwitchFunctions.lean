module

public import Continuum.BoundaryControl
public import Continuum.MultiplierSeries

/-!
# Real switching functions stable under products and complements
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.Band (Window Dom)
open Continuum.Multipliers (Acts)
open Continuum.BoundaryControl (Controls)
open scoped Classical
namespace Continuum.SwitchFunctions

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E} {q : ℝ} {f g : E → ℝ}

/-- The multiplier is bounded between zero and one. Its boundary cost
is uniform over all occupied sets in momentum space. -/
structure Good (D : Window E) (q : ℝ) (f : E → ℝ) : Prop where
  measurable : Measurable f
  range : ∀ x, f x ∈ Icc (0:ℝ) 1
  operator : ∃ (C : ℝ) (T : Dom D →L[ℂ] Dom D), 0 ≤ C ∧
    Acts T (fun x => ↑(f x)) ∧ Controls T q C

theorem norm {T : Dom D →L[ℂ] Dom D} (h : Good D q f) (t : Acts T (fun x => ↑(f x))) :
    ‖T‖ ≤ 1 := by
  refine Multipliers.bound t zero_le_one (ae_of_all _ fun x => ?_)
  rw [Complex.norm_real,Real.norm_of_nonneg (h.range x).1]
  exact (h.range x).2

theorem unit (D : Window E) (q : ℝ) : Good D q (fun _ => 1) := by
  refine ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,
    0,1,le_rfl,?_,BoundaryControl.unit D q⟩
  simp only [Complex.ofReal_one]
  exact Multipliers.one

theorem complement (h : Good D q f) : Good D q (fun x => 1-f x) := by
  obtain ⟨C,T,p,k,v⟩ := h.operator
  refine ⟨measurable_const.sub h.measurable,fun x => ?_,C,1-T,p,?_,
    BoundaryControl.complement v⟩
  · exact ⟨sub_nonneg.mpr (h.range x).2,sub_le_self _ (h.range x).1⟩
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  exact Multipliers.sub Multipliers.one k

theorem product (h : Good D q f) (j : Good D q g) : Good D q (fun x => f x*g x) := by
  obtain ⟨C,T,p,k,v⟩ := h.operator
  obtain ⟨B,U,l,e,d⟩ := j.operator
  refine ⟨h.measurable.mul j.measurable,fun x => ?_,C+B,T ∘L U,add_nonneg p l,?_,
    BoundaryControl.product v d (norm h k) (norm j e)⟩
  · exact ⟨mul_nonneg (h.range x).1 (j.range x).1,
      (mul_le_of_le_one_left (j.range x).1 (h.range x).2).trans (j.range x).2⟩
  simp only [Complex.ofReal_mul]
  exact Multipliers.product k e

theorem finite {ι : Type*} (s : Finset ι) {a : ι → E → ℝ}
    (h : ∀ i ∈ s, Good D q (a i)) : Good D q (fun x => ∏ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using unit D q
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact product (h _ (Finset.mem_insert_self ..)) (ih fun j e => h j (Finset.mem_insert_of_mem e))

theorem join {ι : Type*} (s : Finset ι) {a : ι → E → ℝ}
    (h : ∀ i ∈ s, Good D q (a i)) : Good D q (fun x => 1-∏ i ∈ s, (1-a i x)) :=
  complement (finite s (a := fun i x => 1-a i x) (fun i k => complement (h i k)))

end Continuum.SwitchFunctions
