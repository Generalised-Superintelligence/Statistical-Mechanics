module

public import Lattice.CropBox
public import Lattice.PatternLossHit

/-!
# Cropping an invariant finite-set statistic

An anchor in the finite set determines a translated mask. The crop
differs from the whole set or the empty set only when some displacement
from the anchor crosses the boundary of the mask.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Finset
open scoped Classical
open Lattice.Crystal Lattice.CropBox Lattice.Pattern
namespace Lattice.CropLimit

variable {d : Type*} [Fintype d]

theorem pattern_filter_image (B A : Finset (Grid d)) (m : Grid d) :
    pattern B id A m = (A.filter fun a => a-m ∈ B).image (fun a => a-m) := by
  ext b
  simp only [pattern,mem_filter,id_eq,Finset.mem_image]
  constructor
  · intro h
    exact ⟨m+b,⟨h.2,by simpa only [add_sub_cancel_left] using h.1⟩,by abel⟩
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨hb,by simpa only [add_comm m,sub_add_cancel] using ha⟩

def bound (q : Finset (Grid d) → ℝ) (A : Finset (Grid d)) : ℝ :=
  ∑ S ∈ A.powerset, |q S|

omit [Fintype d] in
theorem bound_nonneg (q : Finset (Grid d) → ℝ) (A : Finset (Grid d)) :
    0 ≤ bound q A := sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype d] in
theorem abs_le_bound (q : Finset (Grid d) → ℝ) {S A : Finset (Grid d)} (h : S ⊆ A) :
    |q S| ≤ bound q A := by
  exact single_le_sum (f:=fun S => |q S|) (fun _ _ => abs_nonneg _) (mem_powerset.mpr h)

theorem crop_bound {q : Finset (Grid d) → ℝ} (inv : Invariant q)
    (B A : Finset (Grid d)) (m : Grid d) : |q (pattern B id A m)| ≤ bound q A := by
  rw [pattern_filter_image,show (fun a : Grid d => a-m) = (fun a => a+(-m)) by
    funext a; exact sub_eq_add_neg _ _,inv]
  exact abs_le_bound q (filter_subset _ _)

theorem anchor_error {q : Finset (Grid d) → ℝ} (q0 : q ∅ = 0) (inv : Invariant q)
    (B A : Finset (Grid d)) (a0 x : Grid d) :
    |q (pattern B id A (a0-x))-hit B x*q A| ≤
      2*bound q A*(∑ a ∈ A, |hit B (x+(a-a0))-hit B x|) := by
  by_cases h : ∀ a ∈ A, (x+(a-a0) ∈ B) ↔ x ∈ B
  · rw [pattern_filter_image]
    by_cases hx : x ∈ B
    · have he : A.filter (fun a => a-(a0-x) ∈ B) = A := filter_true_of_mem fun a ha => by
        rw [show a-(a0-x)=x+(a-a0) by abel]
        exact (h a ha).mpr hx
      rw [he,show (fun a : Grid d => a-(a0-x)) = (fun a => a+(-(a0-x))) by
        funext a; exact sub_eq_add_neg _ _,inv,hit,ite_eq_left hx,one_mul,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (bound_nonneg q A))
        (sum_nonneg fun _ _ => abs_nonneg _)
    · have he : A.filter (fun a => a-(a0-x) ∈ B) = ∅ := filter_false_of_mem fun a ha => by
        rw [show a-(a0-x)=x+(a-a0) by abel]
        exact fun ht => hx ((h a ha).mp ht)
      rw [he,Finset.image_empty,q0,hit,ite_eq_right hx,zero_mul,sub_zero,abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (bound_nonneg q A))
        (sum_nonneg fun _ _ => abs_nonneg _)
  · push Not at h
    obtain ⟨a,ha,hbad⟩ := h
    have he : |hit B (x+(a-a0))-hit B x| = 1 := by
      by_cases h1 : x+(a-a0) ∈ B <;> by_cases h2 : x ∈ B <;> simp [hit,h1,h2] at hbad ⊢
    have h1 : 1 ≤ ∑ a ∈ A, |hit B (x+(a-a0))-hit B x| := by
      rw [← he]
      exact single_le_sum (f := fun a => |hit B (x+(a-a0))-hit B x|)
        (fun _ _ => abs_nonneg _) ha
    have hx : |hit B x*q A| ≤ bound q A := by
      by_cases hx : x ∈ B
      · rw [hit,ite_eq_left hx,one_mul]
        exact abs_le_bound q Finset.Subset.rfl
      · rw [hit,ite_eq_right hx,zero_mul,abs_zero]
        exact bound_nonneg q A
    calc
      _ ≤ |q (pattern B id A (a0-x))|+|hit B x*q A| := abs_sub _ _
      _ ≤ bound q A+bound q A := add_le_add (crop_bound inv B A (a0-x)) hx
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (bound_nonneg q A)]

def anchorEquiv (a0 : Grid d) : Grid d ≃ Grid d where
  toFun x := a0-x
  invFun x := a0-x
  left_inv x := sub_sub_cancel a0 x
  right_inv x := sub_sub_cancel a0 x

theorem crop_error {q : Finset (Grid d) → ℝ} (q0 : q ∅ = 0) (inv : Invariant q)
    (B A : Finset (Grid d)) (a0 : Grid d) :
    |(∑' m, q (pattern B id A m))-(B.card:ℝ)*q A| ≤
      4*bound q A*(∑ a ∈ A, (crossings B (a-a0):ℝ)) := by
  let F := fun x => q (pattern B id A (a0-x))-hit B x*q A
  have he := (PatternSupport.sum_estimate A (fun a x => |hit B (x+(a-a0))-hit B x|)
    (fun a => 2*(crossings B (a-a0):ℝ)) (mul_nonneg (by norm_num) (bound_nonneg q A))
    (fun a _ => PatternLoss.summable_hit_difference B (a-a0))
    (fun a _ => (PatternLoss.hit_difference_sum B (a-a0)).le)
    (anchor_error q0 inv B A a0)).2
  have hS : Summable (fun x => q (pattern B id A (a0-x))) :=
    (anchorEquiv a0).summable_iff.mpr (PatternSupport.crop_summable q0 B id A)
  have hF : (∑' x, F x) = (∑' m, q (pattern B id A m))-(B.card:ℝ)*q A := by
    unfold F
    rw [Summable.tsum_sub hS ((PatternLoss.summable_hit B).mul_right _),
      tsum_mul_right,PatternLoss.hit_sum]
    congr 1
    exact (anchorEquiv a0).tsum_eq (fun m : Grid d => q (pattern B id A m))
  change |∑' x, F x| ≤ _ at he
  rw [hF,← mul_sum] at he
  exact he.trans_eq (by ring)

theorem score_eq (q : Finset (Grid d) → ℝ) (q0 : q ∅ = 0)
    (B A : Finset (Grid d)) :
    score q B id A = (∑' m, q (pattern B id A m))-(A.card:ℝ)*q B := by
  unfold score localValue
  rw [Summable.tsum_sub (PatternSupport.crop_summable q0 B id A)
    ((PatternLoss.summable_hit A).mul_right _),tsum_mul_right,PatternLoss.hit_sum]

#print axioms crop_error

end Lattice.CropLimit
