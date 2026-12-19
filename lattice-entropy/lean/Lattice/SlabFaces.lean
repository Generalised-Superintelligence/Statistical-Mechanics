module

public import Lattice.BoxBoth
public import Lattice.PropagationFaces
public import Lattice.CropTube
public import Lattice.FlowCrops

/-!
# Boundary counts for the three slabs of a width difference
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical Pointwise RealInnerProductSpace ContDiff
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid rect)
open Lattice.CropSecond
open Continuum.WidthOperator (Valid)
open Lattice.BoxCharge (area)
open Lattice.BoxQuiet (Same)
open Lattice.BoxScreen (Gap)
open Lattice.PropagationFaces
open Lattice.BoxBoth (Boundary)
open Lattice.Pattern (pattern)
namespace Lattice.SlabFaces

variable {d : Type*} [Fintype d] {r H : ℕ} {w : d → ℝ} {b : ℝ} {i : d}
  {X Y Z : Finset (Grid d)}

theorem norm_cast (x : Grid d) : ‖latticeCast x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    change ‖(x j : ℝ)‖ ≤ ‖x‖
    rw [Int.norm_cast_real]
    exact norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    rw [← Int.norm_cast_real]
    exact norm_le_pi_norm (latticeCast x) j

theorem frame (hw : Valid w) (i : d) (ub : b ≤ 2) :
    ∀ x ∈ rect r (Function.update w i (b+2)), ‖x‖ ≤ 4*(r:ℝ) := by
  intro x hx
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have v : Function.update w i (b+2) j ≤ 4 := by
    by_cases h : j=i
    · subst j;rw [Function.update_self];linarith
    simpa [Function.update_of_ne h] using (hw j).2
  obtain ⟨l,u⟩ := (mem_rect _ _ _).mp hx j
  rw [Int.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ x j by exact_mod_cast l)]
  exact ((Int.cast_le.mpr u.le).trans (Int.floor_le _)).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left v (Nat.cast_nonneg r))

theorem separation (hw : Valid w) (i : d) (hb : 1 ≤ b) (ub : b ≤ 2) (r : ℕ) :
    Gap (low w i b r) (high w i b r) r := by
  refine ⟨fun x hx => frame hw i ub x (low_subset w i b r hx),
    fun y hy => frame hw i ub y (high_subset w i b r hy),?_⟩
  intro x hx y hy
  rw [norm_sub_rev]
  apply le_trans _ (norm_le_pi_norm (y-x) i)
  rw [Pi.sub_apply,Int.norm_eq_abs]
  exact_mod_cast (low_high_separation w i hb r hx hy).trans (le_abs_self _)

def top (w : d → ℝ) (i : d) (t : ℝ) (r : ℕ) : Grid d :=
  fun j => ⌊(r:ℝ)*Function.update w i t j⌋

theorem full (hw : Valid w) (i : d) {t : ℝ} (ht : t ≤ 4) (r n : ℕ) :
    PropagationRange.Covers (rect r (Function.update w i t)) (layer r n (top w i t r)) n := by
  have e : rect r (Function.update w i t) = CropLimit.axisBox 0 (top w i t r) := by
    ext x
    simp only [CropLimit.mem_axisBox,mem_rect,Pi.zero_apply,top]
  rw [e]
  apply covers_box
  intro j
  have v : Function.update w i t j ≤ 4 := by
    by_cases h : j=i
    · subst j;simpa
    simpa [Function.update_of_ne h] using (hw j).2
  apply (Int.cast_le (R:=ℝ)).mp
  unfold top
  refine (Int.floor_le _).trans ?_
  push_cast
  simpa [mul_comm] using mul_le_mul_of_nonneg_left v (Nat.cast_nonneg r)

theorem close {x y : Grid d} (h : ‖x-y‖ ≤ 9*(H:ℝ)) : Propagation.Near (9*H) x y := by
  intro j
  rw [norm_sub_rev] at h
  have q := (norm_le_pi_norm (y-x) j).trans h
  rw [Pi.sub_apply,Int.norm_eq_abs] at q
  exact_mod_cast q

theorem from_area {u : ℝ} (hr : 1 ≤ r) (h : |areaInv d r| * (X.card:ℝ) ≤ u) :
    X.card ≤ u * area d r := by
  have pos : (0:ℝ) < r := by positivity
  unfold areaInv at h
  rw [abs_of_pos (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  rw [area,← mul_div_assoc,le_div_iff₀ pos,mul_comm]
  exact h

#print axioms separation

theorem stability {x y : Grid d} (hb : 1 ≤ b)
    (a : y ∈ low w i b r ↔ x ∈ low w i b r)
    (c : y ∈ rect r (Function.update w i (b+1)) ↔ x ∈ rect r (Function.update w i (b+1)))
    (e : y ∈ rect r (Function.update w i (b+2)) ↔ x ∈ rect r (Function.update w i (b+2))) :
    Same (low w i b r) (high w i b r) (middle w i b r) x y := by
  rw [← low_middle_eq w i hb r] at c
  rw [← CropSecond.partition w i b r] at e
  simp only [Finset.mem_union] at c e
  have u := Finset.disjoint_left.mp (disjoint_low_middle w i b r)
  have v := Finset.disjoint_left.mp (disjoint_middle_high w i b r)
  have z := Finset.disjoint_left.mp (disjoint_low_high w i hb r)
  unfold Same
  have ux := @u x
  have uy := @u y
  have vx := @v x
  have vy := @v y
  have zx := @z x
  have zy := @z y
  refine ⟨a.symm,?_,?_⟩ <;> grind only

theorem union_cost {V U : ℝ} {P Q : Finset (Grid d)}
    (h : (P.card:ℝ) ≤ U) (k : (Q.card:ℝ) ≤ V) :
    ((P ∪ Q).card:ℝ) ≤ U + V := by
  exact le_trans (by exact_mod_cast Finset.card_union_le P Q) (add_le_add h k)

theorem boundary (hr : 1 ≤ r) (hw : Valid w) (i : d) (hb : 1 ≤ b) (ub : b ≤ 2) :
    Boundary (low w i b r) (high w i b r) (middle w i b r) r (27*coefficient d) := by
  intro H _ h
  let A := upper w i b r
  let B := top w i (b+1) r
  let C := top w i (b+2) r
  let L : Grid d → Finset (Grid d) := layer r (9*H)
  refine ⟨L A ∪ L B ∪ L C,?_,?_⟩
  · have k (t : Grid d) := from_area hr (normalized t hr (show 9*H ≤ 30*r by omega))
    refine (union_cost (union_cost (k A) (k B)) (k C)).trans_eq ?_
    push_cast
    ring
  · intro x hx y hy
    simp only [Finset.mem_union,not_or] at hx
    exact stability hb (covers_low hw i b r _ _ hx.1.1 _ (close hy))
      (full hw i (show b+1 ≤ 4 by linarith) _ _ _ hx.1.2 _ (close hy))
      (full hw i (show b+2 ≤ 4 by linarith) _ _ _ hx.2 _ (close hy))

#print axioms boundary

end Lattice.SlabFaces
