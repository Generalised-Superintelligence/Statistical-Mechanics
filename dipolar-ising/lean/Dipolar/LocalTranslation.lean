module

public import Dipolar.MixedTile

/-!
# Translating finitely many nonnegative local penalties independently
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open scoped Classical
namespace Dipolar.LocalTranslation

/-- A finite test of the first penalty is bounded by some finite test of the second. -/
structure Covers (f g : Config → ℝ) : Prop where
  nn : ∀ x, 0 ≤ g x
  bound : ∀ y (S : Finset Site), ∃ T : Finset Site, ∑ i ∈ S, f (shift i y) ≤
    ∑ i ∈ T, g (shift i y)

variable {f g f' g' : Config → ℝ}

theorem pointwise (a : ∀ x, 0 ≤ g x) (b : ∀ x, f x ≤ g x) : Covers f g :=
  ⟨a,fun _ S => ⟨S,sum_le_sum fun _ _ => b _⟩⟩

theorem refl (a : ∀ x, 0 ≤ f x) : Covers f f := pointwise a fun _ => le_rfl

theorem move (a : ∀ x, 0 ≤ f x) (u : Site) : Covers (fun x => f (shift u x)) f := by
  refine ⟨a,fun y S => ⟨S.image (u+·),?_⟩⟩
  rw [sum_image (by intro i _ j _;simp)]
  simp only [shift_add,le_refl]

theorem Covers.add (a : Covers f g) (b : Covers f' g') :
    Covers (fun x => f x + f' x) (fun x => g x + g' x) := by
  refine ⟨fun x => add_nonneg (a.nn x) (b.nn x),fun y S => ?_⟩
  obtain ⟨A,p⟩ := a.bound y S
  obtain ⟨B,q⟩ := b.bound y S
  refine ⟨A ∪ B,?_⟩
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (p.trans (sum_le_sum_of_subset_of_nonneg subset_union_left
    fun _ _ _ => a.nn _)) (q.trans (sum_le_sum_of_subset_of_nonneg subset_union_right
    fun _ _ _ => b.nn _))

theorem Covers.scale (a : Covers f g) {t : ℝ} (b : 0 ≤ t) :
    Covers (fun x => t * f x) (fun x => t * g x) := by
  refine ⟨fun x => mul_nonneg b (a.nn x),fun y S => ?_⟩
  obtain ⟨A,p⟩ := a.bound y S
  refine ⟨A,?_⟩
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left p b

theorem Covers.trans (a : Covers f g) (b : Covers g g') : Covers f g' := by
  refine ⟨b.nn,fun y S => ?_⟩
  obtain ⟨A,p⟩ := a.bound y S
  obtain ⟨B,q⟩ := b.bound y A
  exact ⟨B,p.trans q⟩

end Dipolar.LocalTranslation
