module

public import Lattice.SiteBoxes
public import Lattice.Atoms

/-!
# Quantitative Følner estimates for integer cubes

The complement of the retained cube is controlled by the sum of the
one-dimensional crossing fractions, uniformly in the displacement.
-/

@[expose] public section
noncomputable section
open Set Finset
open scoped Classical BigOperators
open Lattice.Crystal Lattice.Atoms
open Lattice.FejerSymbol (box box_mem)
namespace Lattice.PatternCube

variable {d : Type*} [Fintype d]

theorem box_card (n : ℕ) : (box d n).card = (n+1)^(Fintype.card d) := by
  unfold box
  simp only [Fintype.card_piFinset,Int.card_Icc,sub_zero,← Int.natCast_succ,
    Int.toNat_natCast,Finset.prod_const,Finset.card_univ]

theorem coordinate_norm (y : d → ℤ) (i : d) : |(y i:ℝ)| ≤ ‖vec y‖ := by
  have h := PiLp.norm_apply_le (vec y) i
  change ‖(y i:ℝ)‖ ≤ ‖vec y‖ at h
  simpa only [Real.norm_eq_abs] using h

theorem box_norm_bound {n : ℕ} {e : d → ℤ} (he : e ∈ box d n) :
    ‖vec e‖ ≤ (Fintype.card d:ℝ)*n := by
  have hcoord (i : d) : 0 ≤ (e i:ℝ) ∧ (e i:ℝ) ≤ (n:ℝ) := by
    have hi := box_mem.mp he i
    exact ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (e i:ℝ)^2) ≤ _
  have hc : (Fintype.card d:ℝ) ≤ (Fintype.card d:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.le_mul_self (Fintype.card d)
  calc
    _ ≤ ∑ _ : d, (n:ℝ)^2 := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (hcoord i).1 (by positivity)).mpr (hcoord i).2
    _ = (Fintype.card d:ℝ)*(n:ℝ)^2 := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring)

def overlapCoordinate (n : ℕ) (j : ℤ) : Finset ℤ :=
  Finset.Icc (max 0 (-j)) (min (n:ℤ) ((n:ℤ)-j))

theorem inside_box (n : ℕ) (y : d → ℤ) :
    (box d n).filter (fun e => e+y ∈ box d n) =
      Fintype.piFinset (fun i => overlapCoordinate n (y i)) := by
  ext e
  simp only [Finset.mem_filter,box_mem,Fintype.mem_piFinset,overlapCoordinate,Finset.mem_Icc,
    Pi.add_apply,max_le_iff,le_min_iff]
  constructor
  · intro h i
    have h1 := h.1 i
    have h2 := h.2 i
    omega
  · intro h
    exact ⟨fun i => by have hi := h i; omega,fun i => by have hi := h i; omega⟩

theorem coordinate_card (n : ℕ) (j : ℤ) :
    (overlapCoordinate n j).card = ((n:ℤ)+1-|j|).toNat := by
  rw [overlapCoordinate,Int.card_Icc]
  congr 1
  rcases le_total 0 j with h|h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

theorem coordinate_card_real (n : ℕ) (j : ℤ) :
    ((overlapCoordinate n j).card:ℝ) = max 0 ((n:ℝ)+1-|(j:ℝ)|) := by
  rw [coordinate_card]
  rcases le_total 0 ((n:ℤ)+1-|j|) with h|h
  · have hi := Int.toNat_of_nonneg h
    have hr : (((n:ℤ)+1-|j|).toNat:ℝ) = (n:ℝ)+1-|(j:ℝ)| := by exact_mod_cast hi
    have hp : 0 ≤ (n:ℝ)+1-|(j:ℝ)| := by exact_mod_cast h
    rw [hr,max_eq_right hp]
  · have hi := Int.toNat_of_nonpos h
    have hp : (n:ℝ)+1-|(j:ℝ)| ≤ 0 := by exact_mod_cast h
    rw [hi,Nat.cast_zero,max_eq_left hp]

def fraction (n : ℕ) (j : ℤ) : ℝ := ((overlapCoordinate n j).card:ℝ)/((n:ℝ)+1)

theorem fraction_bounds (n : ℕ) (j : ℤ) : 0 ≤ fraction n j ∧ fraction n j ≤ 1 := by
  have hP : 0 < (n:ℝ)+1 := by positivity
  rw [fraction,coordinate_card_real]
  refine ⟨div_nonneg (le_max_left ..) hP.le,(div_le_one hP).mpr ?_⟩
  exact max_le hP.le (sub_le_self _ (abs_nonneg _))

theorem fraction_deficit (n : ℕ) (j : ℤ) :
    1-fraction n j ≤ |(j:ℝ)|/((n:ℝ)+1) := by
  have hP : 0 < (n:ℝ)+1 := by positivity
  rw [fraction,coordinate_card_real,sub_div' hP.ne',div_le_div_iff_of_pos_right hP,one_mul]
  linarith [le_max_right 0 ((n:ℝ)+1-|(j:ℝ)|)]

theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (h : ∀ i, 0 ≤ w i ∧ w i ≤ 1) : 1-(∏ i ∈ s,w i) ≤ ∑ i ∈ s, (1-w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hp : ∏ j ∈ s,w j ≤ 1 := Finset.prod_le_one₀ (fun j _ => (h j).1) (fun j _ => (h j).2)
    calc
      _ = (1-w i)+w i*(1-(∏ j ∈ s,w j)) := by ring
      _ ≤ (1-w i)+(1-(∏ j ∈ s,w j)) := add_le_add le_rfl
        (mul_le_of_le_one_left (sub_nonneg.mpr hp) (h i).2)
      _ ≤ _ := add_le_add le_rfl ih

theorem crossing_ratio (n : ℕ) (y : d → ℤ) :
    (crossings (box d n) y:ℝ)/((box d n).card:ℝ) = 1-∏ i, fraction n (y i) := by
  have hfilter : crossings (box d n) y+((box d n).filter (fun e => e+y ∈ box d n)).card = (box d n).card := by
    rw [crossings,add_comm]
    exact Finset.card_filter_add_card_filter_not (s:=box d n) (fun e => e+y ∈ box d n)
  have hpos : 0 < ((box d n).card:ℝ) := by exact_mod_cast SiteBoxes.card_pos (d:=d) n
  have hr : (crossings (box d n) y:ℝ)+(((box d n).filter (fun e => e+y ∈ box d n)).card:ℝ) = (box d n).card := by exact_mod_cast hfilter
  have hp : (((box d n).filter (fun e => e+y ∈ box d n)).card:ℝ)/((box d n).card:ℝ) =
      ∏ i, fraction n (y i) := by
    rw [inside_box,box_card,Fintype.card_piFinset,Nat.cast_prod]
    simp [fraction,Finset.prod_div_distrib,Nat.cast_pow,Finset.prod_const]
  rw [← hp]
  field_simp
  linarith

theorem crossings_bound (n : ℕ) (y : d → ℤ) :
    (crossings (box d n) y:ℝ) ≤ ((box d n).card:ℝ)*(Fintype.card d:ℝ)*‖vec y‖/((n:ℝ)+1) := by
  have hpos : 0 < ((box d n).card:ℝ) := by exact_mod_cast SiteBoxes.card_pos (d:=d) n
  have hr : (crossings (box d n) y:ℝ)/((box d n).card:ℝ) ≤ (Fintype.card d:ℝ)*‖vec y‖/((n:ℝ)+1) := by
    rw [crossing_ratio]
    calc
      _ ≤ ∑ i : d, (1-fraction n (y i)) := one_sub_prod_le_sum univ _ (fun i => fraction_bounds n (y i))
      _ ≤ ∑ i : d, ‖vec y‖/((n:ℝ)+1) := Finset.sum_le_sum fun i _ =>
        (fraction_deficit n (y i)).trans (div_le_div_of_nonneg_right (coordinate_norm y i) (by positivity))
      _ = _ := by simp [div_eq_mul_inv,mul_assoc]
  exact ((div_le_iff₀ hpos).mp hr).trans_eq (by ring)

#print axioms crossings_bound
#print axioms box_norm_bound
#print axioms box_card

end Lattice.PatternCube
