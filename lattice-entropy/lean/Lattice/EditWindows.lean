module

public import Lattice.LocalRule

/-!
# Localizing a difference of two samples by averaging translated windows
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule
namespace Lattice.EditWindows

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def crop (B : Finset G) (z : G) (A : Finset G) : Finset G := A.filter fun x => x-z ∈ B

def covers (B Z F : Finset G) := ∀ x ∈ F, ∀ i ∈ B, x-i ∈ Z

def centers (B F : Finset G) := (F ×ˢ B).image fun p => p.1 - p.2

theorem covered (B F : Finset G) : covers B (centers B F) F :=
  fun x a i b => mem_image.mpr ⟨(x,i),mem_product.mpr ⟨a,b⟩,rfl⟩

theorem double {B Z V : Finset G} (h : covers B Z V) (p : G → G → ℝ) :
    ∑ z ∈ Z, ∑ x ∈ crop B z V, p z x = ∑ x ∈ V, ∑ i ∈ B, p (x-i) x := by
  simp only [crop,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => x-i) (fun i hi => ?_) (fun i _ j _ e => ?_)
     (fun z hz => ?_) (fun _ _ => rfl)
  · exact mem_filter.mpr ⟨h x hx i hi,by rwa [sub_sub_cancel]⟩
  · exact sub_right_injective e
  · exact ⟨x-z,(mem_filter.mp hz).2,sub_sub_cancel x z⟩

theorem weighted {B Z V : Finset G} (h : covers B Z V) (w : G → ℝ) :
    ∑ z ∈ Z, ∑ x ∈ crop B z V, w (x-z) = V.card * ∑ i ∈ B, w i := by
  rw [double h (fun z x => w (x-z))]
  simp only [sub_sub_cancel,sum_const,nsmul_eq_mul]

def total (q : Finset G → ℝ) (B Z A : Finset G) :=
  ∑ z ∈ Z, q (crop B z A)

theorem increment {B Z F : Finset G} (h : covers B Z F) {x : G} (hx : x ∈ F)
    (q : Finset G → ℝ) (A : Finset G) :
    cost (total q B Z) A x = ∑ i ∈ B, cost q (crop B (x-i) A) x := by
  simp only [cost,total,← sum_sub_distrib]
  have t := double (V := {x}) (Z:=Z) (B:=B)
    (by simpa [covers] using h x hx)
    (fun z y => cost q (crop B z A) y)
  simp only [sum_singleton,cost] at t
  rw [← t]
  refine sum_congr rfl fun z _ => ?_
  simp only [crop,filter_insert,sum_filter,sum_singleton]
  split <;> simp

def Controls (γ : Set G → ℝ) (B : Finset G) (w : G → ℝ) :=
  ∀ i ∈ B, ∀ A C : Set G, (∀ t : G, i+t ∈ B → (t ∈ A ↔ t ∈ C)) →
    |γ A - γ C| ≤ w i

variable {q : Finset G → ℝ} {B Z F : Finset G} {w : G → ℝ}

theorem point_bound (r : Rule q) (h : covers B Z F)
    (c : Controls r.γ B w) {x : G} (hx : x ∈ F)
    {A : Finset G} (ha : x ∉ A) :
    |cost (fun S => B.card * q S - total q B Z S) A x| ≤ ∑ i ∈ B, w i := by
  have t : cost (fun S => B.card * q S - total q B Z S) A x =
      ∑ i ∈ B, (cost q A x - cost q (crop B (x-i) A) x) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← increment h hx]
    unfold cost
    ring
  rw [t]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  have hn : x ∉ crop B (x-i) A := fun e => ha (mem_filter.mp e).1
  rw [r.finite A x ha,r.finite _ _ hn]
  refine c i hi _ _ fun y hy => ?_
  simp only [view,Set.mem_ofPred_eq,crop,mem_filter]
  rw [show x+y-(x-i) = i+y by abel]
  simp [hy]

/-- The localization error scales with the number of unstable sites. -/
theorem difference (r : Rule q) (h : covers B Z F)
    (c : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    {A C V : Finset G} (a : A ⊆ F) (d : C ⊆ F) (v : changes A C V) :
    |B.card * (q A - q C) - (total q B Z A - total q B Z C)| ≤
      V.card * ∑ i ∈ B, w i := by
  have t := SiteChange.bound (F := F) (w := fun _ => ∑ i ∈ B, w i)
    (q := fun S => B.card * q S - total q B Z S)
    (fun _ hx _ _ e => point_bound r h c hx e)
    (fun _ => sum_nonneg fun i _ => p i) a d v
  rw [sum_const,nsmul_eq_mul] at t
  refine le_trans (le_of_eq ?_) t
  congr 1
  ring

#print axioms difference

end Lattice.EditWindows
