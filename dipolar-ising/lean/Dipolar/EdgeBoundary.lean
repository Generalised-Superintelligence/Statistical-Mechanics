module

public import Dipolar.HalfMoment

/-!
# Crossing a cut by lattice translations

Every path from a finite set to its complement crosses an edge of the
boundary. The estimate counts starting points and allows holes and
disconnected regions.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.LatticeDecay
open Dipolar.PeriodPath (Move east north)
namespace Dipolar.EdgeBoundary

def exits (D : Finset Site) (a : Site) := D.filter fun i => i+a ∉ D

def perimeter (D : Finset Site) :=
  (exits D (east 1)).card + (exits D (-east 1)).card +
  (exits D (north 1)).card + (exits D (-north 1)).card

variable (D : Finset Site) (a b : Site)

theorem compose : (exits D (a+b)).card ≤ (exits D a).card + (exits D b).card := by
  let T := (exits D (a+b)) \ exits D a
  have image : T.card ≤ (exits D b).card := by
    apply card_le_card_of_injOn (fun i => i+a) _ (add_left_injective a).injOn
    intro i hi
    simp only [T,mem_coe,mem_sdiff,exits,mem_filter] at hi
    exact mem_filter.mpr ⟨by by_contra e; exact hi.2 ⟨hi.1.1,e⟩, by
      rw [add_assoc]; exact hi.1.2⟩
  have sub : exits D (a+b) ⊆ exits D a ∪ T := by
    intro i h
    by_cases q : i ∈ exits D a
    · exact mem_union_left _ q
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,q⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left image _))

theorem step (h : Move 1 a) : (exits D a).card ≤ perimeter D := by
  unfold perimeter
  rcases h with rfl|rfl|rfl|rfl <;> omega

theorem reduce (h : 0 < size a) : ∃ u, Move 1 u ∧ size (a-u) < size a := by
  unfold size at h
  by_cases e : 0 < a.1
  · refine ⟨east 1,Or.inl rfl,?_⟩
    simp [size,east]; omega
  by_cases f : a.1 < 0
  · refine ⟨-east 1,Or.inr (Or.inl rfl),?_⟩
    simp [size,east]; omega
  by_cases g : 0 < a.2
  · refine ⟨north 1,Or.inr (Or.inr (Or.inl rfl)),?_⟩
    simp [size,north]; omega
  · refine ⟨-north 1,Or.inr (Or.inr (Or.inr rfl)),?_⟩
    simp [size,north]; omega

theorem count (D : Finset Site) (a : Site) : (exits D a).card ≤ size a * perimeter D := by
  by_cases p : 0 < size a
  · obtain ⟨u,m,q⟩ := reduce a p
    calc
      (exits D a).card = (exits D (a-u+u)).card := by rw [sub_add_cancel]
      _ ≤ (exits D (a-u)).card + (exits D u).card := compose ..
      _ ≤ size (a-u) * perimeter D + perimeter D := Nat.add_le_add (count D (a-u)) (step D u m)
      _ ≤ size a * perimeter D := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ q
  · have z : a = 0 := by unfold size at p; ext <;> simp <;> omega
    have e : exits D a = ∅ := by ext; simp [z,exits]
    simp [e]
termination_by size a

theorem root : √((exits D a).card : ℝ) ≤ HalfMoment.weight a * √(perimeter D) := by
  rw [HalfMoment.weight,← Real.sqrt_mul (positive _).le]
  apply Real.sqrt_le_sqrt
  have c : ((exits D a).card : ℝ) ≤ size a * (perimeter D:ℝ) := by exact_mod_cast count D a
  exact c.trans (mul_le_mul_of_nonneg_right (by unfold scale; simp) (by positivity))

theorem dual (z : Site → ℝ) :
    ∑ i ∈ exits D a, z i ≤ HalfMoment.weight a * √(perimeter D) * √(∑ i ∈ D, (z i)^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (exits D a) (fun _ => 1) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul (root D a) (Real.sqrt_le_sqrt ?_) (by positivity)
    (mul_nonneg (HalfMoment.nonneg _) (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

end Dipolar.EdgeBoundary
