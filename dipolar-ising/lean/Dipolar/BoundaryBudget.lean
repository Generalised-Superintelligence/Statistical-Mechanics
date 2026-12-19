module

public import Dipolar.SurfaceLeak
public import Thermal.SoftChannel

/-!
# Two costs of a boundary field

A half moment controls the squared norm of the exterior field.
A full moment also controls its absolute sum. We use the latter
only for the remainder after separating the period average.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.EdgeBoundary
open Thermal.PairBudget
namespace Dipolar.BoundaryBudget

def matrix (v : Site → ℝ) (i j : Site) := v (j-i)

def incoming (v : Site → ℝ) (D : Finset Site) := SurfaceLeak.field D id v

def mass (v : Site → ℝ) := ∑' i, v i

def half (v : Site → ℝ) := ∑' i, HalfMoment.weight i * v i

def first (v : Site → ℝ) := ∑' i, scale i * v i

structure Finite (v : Site → ℝ) : Prop where
  nn : ∀ i, 0 ≤ v i
  moment : Summable (fun i => HalfMoment.weight i * v i)

variable {v r : Site → ℝ}

theorem fromFirst (a : ∀ i, 0 ≤ v i) (b : Summable (fun i => scale i * v i)) : Finite v :=
  ⟨a,b.of_nonneg_of_le (fun i => mul_nonneg (HalfMoment.nonneg i) (a i))
    (fun i => mul_le_mul_of_nonneg_right (HalfMoment.le i) (a i))⟩

theorem together (a : Finite v) (b : Finite r) : Finite (v+r) := by
  refine ⟨fun i => add_nonneg (a.nn i) (b.nn i),?_⟩
  simpa only [Pi.add_apply,mul_add] using a.moment.add b.moment

theorem summable (a : Finite v) : Summable v := by
  refine a.moment.of_nonneg_of_le a.nn (fun i => le_mul_of_one_le_left (a.nn i) ?_)
  simpa only [HalfMoment.weight,Real.sqrt_one] using Real.sqrt_le_sqrt (one i)

theorem positive (a : Finite v) : 0 ≤ mass v := tsum_nonneg a.nn

theorem finite_sum (a : Finite v) (e : Site ≃ Site) (S : Finset Site) :
    ∑ j ∈ S, v (e j) ≤ mass v := by
  rw [← sum_image e.injective.injOn]
  exact (summable a).sum_le_tsum _ (fun i _ => a.nn i)

theorem row (a : Finite v) : full (matrix v) (mass v) :=
  fun i S => finite_sum a (Equiv.subRight i) S

theorem column (a : Finite v) : full (fun i j => matrix v j i) (mass v) :=
  fun i S => finite_sum a (Equiv.subLeft i) S

theorem term (a : Finite v) (D : Finset Site) (i j : Site) :
    0 ≤ SurfaceLeak.term D id v i j := by
  unfold SurfaceLeak.term
  split <;> simp [a.nn]

theorem pos (a : Finite v) (D : Finset Site) (i : Site) : 0 ≤ incoming v D i :=
  tsum_nonneg (term a D i)

theorem dominates (a : Finite v) (D : Finset Site) :
    across (matrix v) D (incoming v D) := by
  intro i S b
  have e : ∑ j ∈ S, matrix v i j =
      ∑ x ∈ S.image (Equiv.subRight i), SurfaceLeak.term D id v i x := by
    rw [sum_image (Equiv.subRight i).injective.injOn]
    apply sum_congr rfl
    intro j m
    have z : i+(j-i) = j := by abel
    simp [matrix,SurfaceLeak.term,z,disjoint_left.mp b m]
  rw [e]
  exact (SurfaceLeak.converges a.nn (d := id) a.moment D i).sum_le_tsum _
    (fun j _ => term a D i j)

theorem squared (a : Finite v) (D : Finset Site) :
    ∑ i ∈ D, (incoming v D i)^2 ≤ (half v)^2 * perimeter D :=
  SurfaceLeak.square a.nn (d := id) a.moment D

theorem absolute (a : ∀ i, 0 ≤ v i) (b : Summable (fun i => scale i * v i)) (D : Finset Site) :
    ∑ i ∈ D, incoming v D i ≤ first v * perimeter D := by
  have t (i) (_ : i ∈ D) :=
    SurfaceLeak.converges a (d := id) (fromFirst a b).moment D i
  unfold incoming SurfaceLeak.field first
  rw [← Summable.tsum_finsetSum t,← tsum_mul_right]
  apply Summable.tsum_le_tsum _ (summable_sum t) (b.mul_right _)
  intro j
  have e : ∑ i ∈ D, SurfaceLeak.term D id v i j = (exits D j).card * v j := by
    simp only [SurfaceLeak.term,id,← sum_filter,sum_const,nsmul_eq_mul,exits]
  rw [e,mul_right_comm (scale j)]
  apply mul_le_mul_of_nonneg_right _ (a j)
  have h := count D j
  simp only [scale]
  have g : ((exits D j).card:ℝ) ≤ (size j:ℝ) * perimeter D := by exact_mod_cast h
  linarith only [g,Nat.cast_nonneg (α := ℝ) (perimeter D)]

theorem budget (a : Finite v) {D E S : Finset Site} (b : E ⊆ D)
    (w : S ⊆ D \ E) (i : Site) :
    incoming v D i + ∑ j ∈ S, matrix v i j ≤ incoming v E i := by
  let d (x : Site) := SurfaceLeak.term E id v i x - SurfaceLeak.term D id v i x
  have u (x : Site) : 0 ≤ d x := by
    by_cases m : i+x ∈ D
    · simp only [d,SurfaceLeak.term,id,m,not_true_eq_false,ite_false,sub_zero]
      split <;> simp [a.nn]
    have n : i+x ∉ E := fun r => m (b r)
    simp [d,SurfaceLeak.term,m,n]
  have q := SurfaceLeak.converges a.nn (d := id) a.moment
  have s : Summable d := (q E i).sub (q D i)
  have e : ∑ j ∈ S, matrix v i j = ∑ x ∈ S.image (Equiv.subRight i), d x := by
    rw [sum_image (Equiv.subRight i).injective.injOn]
    apply sum_congr rfl
    intro j m
    obtain ⟨g,h⟩ := mem_sdiff.mp (w m)
    simp [d,matrix,SurfaceLeak.term,show i+(j-i) = j by abel,g,h]
  rw [add_comm,← le_sub_iff_add_le,e]
  unfold incoming SurfaceLeak.field
  rw [← (q E i).tsum_sub (q D i)]
  exact s.sum_le_tsum _ (fun x _ => u x)

theorem mono (a : Finite v) {D E : Finset Site} (b : E ⊆ D) (i : Site) :
    incoming v D i ≤ incoming v E i := by
  simpa using budget a b (empty_subset _) i

theorem cap (a : Finite v) (D : Finset Site) (i : Site) : incoming v D i ≤ mass v := by
  have g := mono a (empty_subset D) i
  simpa [incoming,SurfaceLeak.field,SurfaceLeak.term,mass] using g

theorem add (a : Finite v) (b : Finite r) (D : Finset Site) (i : Site) :
    incoming (v+r) D i = incoming v D i + incoming r D i := by
  have h := (SurfaceLeak.converges a.nn (d := id) a.moment D i).tsum_add
    (SurfaceLeak.converges b.nn (d := id) b.moment D i)
  refine Eq.trans (tsum_congr fun x => ?_) h
  simp only [SurfaceLeak.term,Pi.add_apply]
  split <;> simp

end Dipolar.BoundaryBudget
