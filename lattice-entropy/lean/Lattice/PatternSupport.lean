module

public import Lattice.Pattern
public import Lattice.SiteBoxes

/-!
# Finite support of the translated lattice sums
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.Pattern
namespace Lattice.PatternSupport

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q : Finset G → ℝ} {B W A : Finset G} {h : G → G}

def candidates (B : Finset G) (h : G → G) (A : Finset G) :=
  A ∪ B.biUnion (fun i => A.image (fun z => z - h i))

theorem empty_of_not_mem {m : G} (out : m ∉ candidates B h A) :
    m ∉ A ∧ ∀ i ∈ B, m + h i ∉ A := by
  simp only [candidates,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image] at out
  exact ⟨fun w => out (.inl w), fun i a b => out (.inr ⟨i,a,_,b,add_sub_cancel_right _ _⟩)⟩

theorem local_zero (p : q ∅ = 0) {m : G} (out : m ∉ candidates B h A) :
    localValue q B h A m = 0 := by
  obtain ⟨a,b⟩ := empty_of_not_mem out
  have e : pattern B h A m = ∅ := Finset.filter_eq_empty_iff.mpr b
  simp [localValue,e,hit,a,p]

theorem local_summable (p : q ∅ = 0) (B : Finset G) (h : G → G) (A : Finset G) :
    Summable (localValue q B h A) :=
  summable_of_ne_finset_zero (s:=candidates B h A) fun _ t => local_zero p t

theorem crop_summable (p : q ∅ = 0) (B : Finset G) (h : G → G) (A : Finset G) :
    Summable (fun m => q (pattern B h A m)) := by
  apply summable_of_ne_finset_zero (s:=candidates B h A)
  intro m t
  have e : pattern B h A m = ∅ := Finset.filter_eq_empty_iff.mpr (empty_of_not_mem t).2
  rw [e,p]

omit [DecidableEq G] in
theorem translated {f : G → ℝ} (p : Summable f) (y : G) :
    Summable (fun m => f (m+y)) :=
  p.comp_injective (Equiv.addRight y).injective

omit [DecidableEq G] in
theorem translate_sum (f : G → ℝ) (y : G) :
    (∑' m, f (m+y)) = ∑' m, f m :=
  (Equiv.addRight y).tsum_eq f

theorem blur_summable (p : q ∅ = 0) (B : Finset G) (h : G → G) (W A : Finset G) :
    Summable (fun m => ∑ e ∈ W, localValue q B h A (m+e)) :=
  summable_sum fun e _ => translated (local_summable p B h A) e

theorem blur_sum (p : q ∅ = 0) (B : Finset G) (h : G → G) (W A : Finset G) :
    (∑' m, ∑ e ∈ W, localValue q B h A (m+e)) = W.card * score q B h A := by
  rw [Summable.tsum_finsetSum (fun e _ => translated (local_summable p B h A) e)]
  simp only [translate_sum,score,Finset.sum_const,nsmul_eq_mul]

omit [AddCommGroup G] [DecidableEq G] in
theorem sum_estimate {U : Type*} {M : ℝ} {F : G → ℝ} (s : Finset U) (g : U → G → ℝ)
    (b : U → ℝ) (p : 0 ≤ M) (u : ∀ i ∈ s, Summable (g i))
    (v : ∀ i ∈ s, (∑' m, g i m) ≤ b i)
    (h : ∀ m, |F m| ≤ M * ∑ i ∈ s, g i m) :
    Summable F ∧ |∑' m, F m| ≤ M * ∑ i ∈ s, b i := by
  have sg : Summable (fun m => M*∑ i ∈ s, g i m) :=
    (summable_sum u).mul_left M
  have n := Summable.of_nonneg_of_le (fun m => abs_nonneg (F m)) h sg
  have ns : Summable (fun m => ‖F m‖) := by simpa only [Real.norm_eq_abs] using n
  have sf := ns.of_norm
  refine ⟨sf,?_⟩
  have bnd := norm_tsum_le_tsum_norm ns
  simp only [Real.norm_eq_abs] at bnd
  refine bnd.trans ((n.tsum_le_tsum h sg).trans ?_)
  rw [tsum_mul_left,Summable.tsum_finsetSum u]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum v) p

end Lattice.PatternSupport
