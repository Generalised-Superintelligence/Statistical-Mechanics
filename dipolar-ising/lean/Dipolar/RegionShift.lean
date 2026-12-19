module

public import Dipolar.EdgeBoundary
public import Thermal.LocalPressure

/-!
# Shifting a finite region

The sum of a bounded allocation changes only on the two sides
of the cut. The region can have arbitrary shape.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.EdgeBoundary
namespace Dipolar.RegionShift

def translate (D : Finset Site) (a : Site) := D.image (fun i => i+a)

variable (D : Finset Site) (a b : Site)

theorem mem (x : Site) : x ∈ translate D a ↔ x-a ∈ D := by
  simp only [translate,mem_image]
  exact ⟨by rintro ⟨i,h,rfl⟩; rwa [add_sub_cancel_right],
    fun h => ⟨x-a,h,sub_add_cancel ..⟩⟩

theorem card : (translate D a).card = D.card :=
  card_image_of_injective D (add_left_injective a)

theorem sum (f : Site → ℝ) : ∑ j ∈ translate D a, f j = ∑ i ∈ D, f (i+a) :=
  sum_image (add_left_injective a).injOn

theorem sides :
    exits (translate D a) b = translate (exits D b) a := by
  ext x
  simp only [exits,mem_filter,mem]
  rw [show x+b-a = x-a+b by abel]

theorem boundary : perimeter (translate D a) = perimeter D := by
  simp only [perimeter,sides,card]

theorem singleton (i : Site) : perimeter {i} ≤ 4 := by
  have p (x : Site) : (exits {i} x).card ≤ 1 :=
    (card_filter_le ..).trans (card_singleton _).le
  unfold perimeter
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (p _) (p _)) (p _)) (p _)

theorem difference : (translate D a \ D).card ≤ size a * perimeter D := by
  have e : translate D a \ D = translate (exits D a) a := by
    ext i
    simp only [mem_sdiff,mem,exits,mem_filter,sub_add_cancel]
  rw [e,card]
  exact EdgeBoundary.count D a

theorem small {B : ℝ} {f : Site → ℝ} (u : ∀ i, |f i| ≤ B) :
    |∑ i ∈ D, f i| ≤ D.card * B := by
  have q := sum_le_sum (s := D) fun i _ => u i
  rw [sum_const,nsmul_eq_mul] at q
  exact (abs_sum_le_sum_abs ..).trans q

theorem travel {B : ℝ} (h : 0 ≤ B) {f : Site → ℝ} (u : ∀ i, |f i| ≤ B) :
    |(∑ i ∈ D, f (i+a)) - ∑ i ∈ D, f i| ≤ 2 * size a * B * perimeter D := by
  let T := translate D a
  have v : (T \ D).card = (D \ T).card := card_sdiff_comm (card D a)
  have q : ((T \ D).card : ℝ) ≤ (size a:ℝ)*perimeter D := by
    exact_mod_cast difference D a
  have z : (∑ i ∈ T, f i) - ∑ i ∈ D, f i =
      (∑ i ∈ T \ D, f i) - ∑ i ∈ D \ T, f i := by
    have r := sum_sdiff (f := f) (show T ∩ D ⊆ T from inter_subset_left)
    have t := sum_sdiff (f := f) (show T ∩ D ⊆ D from inter_subset_right)
    have p : T \ (T ∩ D) = T \ D := by ext; simp
    have w : D \ (T ∩ D) = D \ T := by ext; simp
    rw [p] at r
    rw [w] at t
    linarith only [r,t]
  rw [← sum D a f,z]
  refine (abs_sub ..).trans ((add_le_add (small (T \ D) u) (small (D \ T) u)).trans ?_)
  rw [← v]
  linarith only [mul_le_mul_of_nonneg_right q h]

end Dipolar.RegionShift
