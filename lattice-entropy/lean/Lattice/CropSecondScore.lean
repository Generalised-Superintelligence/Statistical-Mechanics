module

public import Lattice.CropBox
public import Lattice.PatternLossHit

/-! Translation invariance and the mixed local statistic. -/

@[expose] public section
noncomputable section
open Set Function
open scoped Classical BigOperators Pointwise
open Lattice.CropBox Lattice.Pattern Lattice.PatternSupport
namespace Lattice.CropSecond

variable {d : Type*} [Fintype d] {q : Finset (Grid d) → ℝ}

theorem score_eq (hq : q ∅=0) (B A : Finset (Grid d)) :
    score q B id A = (∑' m, q (pattern B id A m)) - (A.card:ℝ)*q B := by
  rw [score]
  simp only [localValue]
  rw [← PatternLoss.hit_sum A, ← tsum_mul_right, ←
    (crop_summable hq B id A).tsum_sub ((PatternLoss.summable_hit A).mul_right (q B))]

theorem pattern_translate (B A : Finset (Grid d)) (v m : Grid d) :
    pattern (B.image fun x => x+v) id A m =
      (pattern B id A (m+v)).image (fun x => x+v) := by
  ext x
  simp only [pattern,Finset.mem_filter,Finset.mem_image,id_eq]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hx⟩
    exact ⟨a,⟨ha,by simpa only [add_assoc,add_comm a v] using hx⟩,rfl⟩
  · rintro ⟨a,⟨ha,hm⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,by simpa only [add_assoc,add_comm a v] using hm⟩

theorem score_translate (hq : q ∅=0) (hI : Invariant q) (B A : Finset (Grid d)) (v : Grid d) :
    score q (B.image fun x => x+v) id A = score q B id A := by
  rw [score_eq hq,score_eq hq,hI]
  have e (m : Grid d) : q (pattern (B.image fun x => x+v) id A m) =
      q (pattern B id A (m+v)) := by
    rw [pattern_translate]
    exact hI _ _
  simp_rw [e]
  rw [translate_sum (fun m => q (pattern B id A m)) v]

def mixedLocal (q : Finset (Grid d) → ℝ) (X Y Z A : Finset (Grid d)) (m : Grid d) :=
  mixed q (pattern X id A m) (pattern Y id A m) (pattern Z id A m) -
    hit A m * mixed q X Y Z

theorem mixed_local_eq (X Y Z A : Finset (Grid d)) (m : Grid d) :
    mixedLocal q X Y Z A m =
      (localValue q (X∪Y∪Z) id A m+localValue q Z id A m) -
        (localValue q (X∪Z) id A m+localValue q (Y∪Z) id A m) := by
  simp only [mixedLocal,mixed,localValue,pattern,Finset.filter_union]
  ring

theorem mixed_summable (hq : q ∅=0) (X Y Z A : Finset (Grid d)) :
    Summable (mixedLocal q X Y Z A) := by
  have h := ((local_summable hq (X∪Y∪Z) id A).add (local_summable hq Z id A)).sub
    ((local_summable hq (X∪Z) id A).add (local_summable hq (Y∪Z) id A))
  exact h.congr (fun m => (mixed_local_eq X Y Z A m).symm)

theorem mixed_abs_summable (hq : q ∅=0) (X Y Z A : Finset (Grid d)) :
    Summable (fun m => |mixedLocal q X Y Z A m|) := (mixed_summable hq X Y Z A).abs

theorem mixed_sum (hq : q ∅=0) (X Y Z A : Finset (Grid d)) :
    (∑' m, mixedLocal q X Y Z A m) =
      (score q (X∪Y∪Z) id A+score q Z id A) -
        (score q (X∪Z) id A+score q (Y∪Z) id A) := by
  simp_rw [mixed_local_eq]
  rw [Summable.tsum_sub
    ((local_summable hq (X∪Y∪Z) id A).add (local_summable hq Z id A))
    ((local_summable hq (X∪Z) id A).add (local_summable hq (Y∪Z) id A)),
    Summable.tsum_add (local_summable hq (X∪Y∪Z) id A) (local_summable hq Z id A),
    Summable.tsum_add (local_summable hq (X∪Z) id A) (local_summable hq (Y∪Z) id A)]
  rfl

#print axioms score_translate
#print axioms mixed_summable
#print axioms mixed_sum

end Lattice.CropSecond
