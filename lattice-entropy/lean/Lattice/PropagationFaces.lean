module

public import Lattice.PropagationRange
public import Lattice.CropLimitBox
public import Lattice.CropSecondGeometry

/-!
# A two-sided boundary layer for each rectangular separator
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
open Lattice.CropBox (Grid rect)
open Lattice.CropSecond (low)
open Lattice.CropLimit (axisBox mem_axisBox card_axisBox)
open Lattice.Propagation (Near)
open Lattice.PropagationRange (Covers)
open Lattice.Rescale (areaInv)
open Continuum.WidthOperator (Valid)
namespace Lattice.PropagationFaces

variable {d : Type*} [Fintype d] {r n : ℕ} {b : Grid d}

def face (r n : ℕ) (j : d) (t : ℤ) : Finset (Grid d) :=
  axisBox (fun u => if u=j then t-n else -(n:ℤ))
    (fun u => if u=j then t+n else 4*(r:ℤ)+n)

def layer (r n : ℕ) (b : Grid d) :=
  Finset.univ.biUnion fun j => face r n j 0 ∪ face r n j (b j)

theorem mem_layer {x : Grid d} (a : ∀ u, -(n:ℤ) ≤ x u ∧ x u < 4*(r:ℤ)+n)
    (j : d) (h : x j < n ∨ (b j-(n:ℤ) ≤ x j ∧ x j < b j+n)) : x ∈ layer r n b := by
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
  rcases h with l|l
  · left
    apply mem_axisBox.mpr
    intro u
    by_cases e : u = j
    · subst u;simpa using And.intro (a j).1 l
    simpa [e] using a u
  right
  apply mem_axisBox.mpr
  intro u
  by_cases e : u = j
  · subst u;simpa using l
  simpa [e] using a u

theorem covers_box (h : ∀ j, b j ≤ 4*(r:ℤ)) :
    Covers (axisBox 0 b) (layer r n b) n := by
  intro x hx y hy
  simp only [mem_axisBox,Pi.zero_apply]
  constructor
  · intro z j
    have a (u : d) : -(n:ℤ) ≤ x u ∧ x u < 4*(r:ℤ)+n := by
      have f := z u
      have g := h u
      have q := abs_le.mp (hy u)
      omega
    have v := z j
    have w := abs_le.mp (hy j)
    by_contra u
    exact hx (mem_layer a j (by omega))
  · intro z j
    have a (u : d) : -(n:ℤ) ≤ x u ∧ x u < 4*(r:ℤ)+n := by
      have f := z u
      have g := h u
      omega
    have v := z j
    have w := abs_le.mp (hy j)
    by_contra u
    exact hx (mem_layer a j (by omega))

theorem card_face (r n : ℕ) (j : d) (t : ℤ) :
    (face r n j t).card = 2*n * (4*r+2*n)^(Fintype.card d-1) := by
  rw [face,card_axisBox,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp only [ite_true];omega
  calc
    _ = ∏ _ ∈ Finset.univ.erase j, (4*r+2*n) := by
      apply Finset.prod_congr rfl
      intro u hu
      simp only [ite_eq_right (Finset.mem_erase.mp hu).1]
      omega
    _ = _ := by simp

theorem card_layer (r n : ℕ) (b : Grid d) :
    (layer r n b).card ≤ Fintype.card d * (4*n*(4*r+2*n)^(Fintype.card d-1)) := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : d, (4*n*(4*r+2*n)^(Fintype.card d-1)) := by
      refine Finset.sum_le_sum fun j _ => (Finset.card_union_le ..).trans ?_
      rw [card_face,card_face]
      exact le_of_eq (by ring)
    _ = _ := by simp

def upper (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) (j : d) :=
  min ⌊(r:ℝ)*Function.update w i (a+2) j⌋ (if j=i then (r:ℤ) else 4*(r:ℤ))

theorem low_box (hw : Valid w) (i : d) (a : ℝ) (r : ℕ) :
    low w i a r = axisBox 0 (upper w i a r) := by
  ext x
  simp only [low,Finset.mem_filter,CropSecond.mem_rect,mem_axisBox,Pi.zero_apply,upper,lt_min_iff]
  constructor
  · rintro ⟨h,p⟩ j
    refine ⟨(h j).1,(h j).2,?_⟩
    split
    next e => subst j;exact p
    next e =>
      have g := (h j).2
      rw [Function.update_of_ne e] at g
      have u : ⌊(r:ℝ)*w j⌋ ≤ (4:ℤ)*r := by
        apply (Int.cast_le (R:=ℝ)).mp
        refine (Int.floor_le _).trans ?_
        push_cast
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (hw j).2 (Nat.cast_nonneg r)
      exact g.trans_le u
  · intro h
    exact ⟨fun j => ⟨(h j).1,(h j).2.1⟩,by simpa using (h i).2.2⟩

theorem covers_low (hw : Valid w) (i : d) (a : ℝ) (r n : ℕ) :
    Covers (low w i a r) (layer r n (upper w i a r)) n := by
  rw [low_box hw]
  apply covers_box
  intro j
  unfold upper
  apply min_le_of_right_le
  split <;> omega

#print axioms covers_low
#print axioms card_layer

def coefficient (d : Type*) [Fintype d] := (Fintype.card d:ℝ)*4*64^(Fintype.card d-1)

theorem normalized (b : Grid d) (hr : 1 ≤ r) (hn : n ≤ 30*r) :
    |areaInv d r| * ((layer r n b).card:ℝ) ≤ coefficient d * n := by
  rcases isEmpty_or_nonempty d with ed|nd
  · have zero := card_layer r n b
    simp only [Fintype.card_eq_zero,zero_mul,Nat.le_zero] at zero
    simp [zero,coefficient]
  have h : (0:ℝ) < r := by positivity
  have e : (r:ℝ)^Fintype.card d = (r:ℝ)^(Fintype.card d-1)*r := by
    rw [← pow_succ,Nat.sub_add_cancel Fintype.card_pos]
  have c : (layer r n b).card ≤ Fintype.card d * (4*n*(64*r)^(Fintype.card d-1)) := by
    refine (card_layer ..).trans ?_
    gcongr
    omega
  rw [areaInv,abs_of_pos (by positivity : 0 < (r:ℝ)/r^Fintype.card d),e]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr c) (by positivity)).trans ?_
  push_cast
  unfold coefficient
  rw [mul_pow]
  apply le_of_eq
  field_simp

#print axioms normalized

end Lattice.PropagationFaces
