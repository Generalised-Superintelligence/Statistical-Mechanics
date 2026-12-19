module

public import Dipolar.RegionShift

/-!
# From entropy allocations to a perimeter error in the pressure

For a periodic exterior it suffices to test translations that leave
its absolute label fixed. Moving the summation set by the remaining
fraction of a period costs a boundary term.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.EdgeBoundary
open Dipolar.PeriodPath Dipolar.RegionShift Thermal.LocalPressure
namespace Dipolar.EntropySurface

abbrev Region := Finset Site

def fits (L : Region → ℝ) (C : ℝ) :=
  ∀ Q : Region, ∃ a : Site → ℝ, ∀ D ⊆ Q, |L D - ∑ i ∈ D, a i| ≤ C * perimeter D

def periodic (L : Region → ℝ) (n : ℕ) :=
  ∀ D u, Move n u → L (translate D u) = L D

variable {L : Region → ℝ} {C B : ℝ} {n : ℕ}

theorem combined (per : periodic L n) (D : Region) (t : List Site) (h : ∀ u ∈ t, Move n u) :
    L (translate D t.sum) = L D := by
  induction t with
  | nil =>
    have e : translate D 0 = D := by ext; simp [RegionShift.mem]
    rw [List.sum_nil,e]
  | cons u t ih =>
    have e : translate D (u+t.sum) = translate (translate D t.sum) u := by
      ext i; simp only [RegionShift.mem,sub_add_eq_sub_sub]
    rw [List.sum_cons,e,per _ _ (h _ (List.mem_cons_self ..))]
    exact ih fun v hv => h v (List.mem_cons_of_mem _ hv)

theorem bounded (fit : fits L C) (nn : 0 ≤ C) (base : ∀ i, |L {i}| ≤ B)
    (Q : Region) :
    ∃ a : Site → ℝ, (∀ i, |a i| ≤ B + 4*C) ∧
      ∀ D ⊆ Q, |L D - ∑ i ∈ D, a i| ≤ C * perimeter D := by
  obtain ⟨a,g⟩ := fit Q
  refine ⟨fun i => if i ∈ Q then a i else 0,fun i => ?_,fun D h => ?_⟩
  · have w := (abs_nonneg _).trans (base i)
    dsimp only
    split
    next hi =>
      have t := g {i} (singleton_subset_iff.mpr hi)
      rw [sum_singleton] at t
      have b : (perimeter {i}:ℝ) ≤ 4 := by exact_mod_cast RegionShift.singleton i
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp t).2,(abs_le.mp (base i)).1,
        mul_le_mul_of_nonneg_left b nn],by linarith only [(abs_le.mp t).1,
        (abs_le.mp (base i)).2,mul_le_mul_of_nonneg_left b nn]⟩
    next => rw [abs_zero]; positivity
  · simp only [sum_ite_mem,inter_eq_left.mpr h]
    exact g D h

def copies (p : 0 < n) (D T : Region) :=
  T.biUnion fun j => translate D (path p j).steps.sum

theorem test (p : 0 < n) (per : periodic L n) (D T : Region)
    {Q : Region} (incl : copies p D T ⊆ Q)
    {a : Site → ℝ} (nn : 0 ≤ B) (bound : ∀ i, |a i| ≤ B)
    (good : ∀ A ⊆ Q, |L A - ∑ i ∈ A, a i| ≤ C * perimeter A) :
    ∀ j ∈ T, |L D - ∑ i ∈ D, a (i+j)| ≤ (C + 4 * n * B) * perimeter D := by
  intro j hj
  let g := path p j
  have sub : translate D g.steps.sum ⊆ Q := fun _ h => incl (mem_biUnion.mpr ⟨j,hj,h⟩)
  have t := good _ sub
  rw [combined per _ _ g.allowed,boundary,RegionShift.sum] at t
  have f := travel D g.base nn (f := fun x => a (x+g.steps.sum)) (fun _ => bound _)
  simp only [add_assoc,g.endpt] at f
  have w : (size g.base:ℝ) ≤ 2*n := by exact_mod_cast g.small
  have z := mul_le_mul_of_nonneg_right w (show 0 ≤ B * perimeter D by positivity)
  exact (abs_sub_le _ (∑ i ∈ D, a (i+g.steps.sum)) _).trans (by
    rw [abs_sub_comm _ (∑ i ∈ D, a (i+j))]
    linarith only [f,t,z])

theorem bulk (p : 0 < n) (per : periodic L n) (fit : fits L C)
    (nn : 0 ≤ C) (base : ∀ i, |L {i}| ≤ B) :
    ∃ q : ℝ, ∀ D : Region, |L D - D.card * q| ≤ (C+4*n*(B+4*C))*perimeter D := by
  apply Thermal.LocalPressure.bulk (L := L) (E := fun D => (C+4*n*(B+4*C))*perimeter D)
  intro D T
  obtain ⟨a,u,v⟩ := bounded fit nn base (copies p D T ∪ copies p T D)
  have h := (abs_nonneg _).trans (u 0)
  exact ⟨a,test p per D T subset_union_left h u v,test p per T D subset_union_right h u v⟩

end Dipolar.EntropySurface
