module

public import Thermal.Gibbs

/-!
# Information carried by a finite set of observations

Only the sample space must be finite. A sample can record extended
objects, with a different amount of information at each site.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace Thermal.Observation

variable {Ω I α : Type*} [Fintype Ω] [DecidableEq α]
variable (X : I → Ω → α) (p : Ω → ℝ)

def cell (A : Finset I) (x : Ω) := univ.filter fun y => ∀ i ∈ A, X i y = X i x

def mass (A : Finset I) (x : Ω) := ∑ y ∈ cell X A x, p y

def info (A : Finset I) := ∑ x, p x * (-log (mass X p A x))

variable {X p} {A B : Finset I} {x y z : Ω}

theorem mem : y ∈ cell X A x ↔ ∀ i ∈ A, X i y = X i x := by simp [cell]

theorem refl (X : I → Ω → α) (A : Finset I) (x : Ω) : x ∈ cell X A x :=
  mem.mpr (fun _ _ => rfl)

theorem swap (h : y ∈ cell X A x) : x ∈ cell X A y :=
  mem.mpr fun i hi => (mem.mp h i hi).symm

theorem trans (h : z ∈ cell X A y) (k : y ∈ cell X A x) : z ∈ cell X A x :=
  mem.mpr fun i hi => (mem.mp h i hi).trans (mem.mp k i hi)

theorem same (p : Ω → ℝ) (h : y ∈ cell X A x) : mass X p A y = mass X p A x := by
  have e : cell X A y = cell X A x := by
    ext u
    exact ⟨fun m => trans m h,fun m => trans m (swap h)⟩
  rw [mass,e,mass]

theorem less (u : A ⊆ B) (h : y ∈ cell X B x) : y ∈ cell X A x :=
  mem.mpr fun i hi => mem.mp h i (u hi)

theorem union [DecidableEq I] : y ∈ cell X (A ∪ B) x ↔ y ∈ cell X A x ∧ y ∈ cell X B x := by
  simp only [mem,mem_union]
  exact ⟨fun g => ⟨fun i h => g i (Or.inl h),fun i h => g i (Or.inr h)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem positive (X : I → Ω → α) (pos : ∀ x, 0 < p x) (A : Finset I) (x : Ω) :
    0 < mass X p A x :=
  sum_pos (fun i _ => pos i) ⟨x,refl ..⟩

theorem restricted (X : I → Ω → α) (pos : ∀ x, 0 < p x)
    (A : Finset I) (x : Ω) :
    ∑ y ∈ cell X A x, p y / mass X p A y = 1 := by
  calc
    _ = ∑ y ∈ cell X A x, p y / mass X p A x :=
      sum_congr rfl fun y hy => by rw [same p hy]
    _ = 1 := by rw [← sum_div]; exact div_self (positive X pos A x).ne'

theorem exchange (X : I → Ω → α) (A : Finset I) (f : Ω → Ω → ℝ) :
    ∑ x, ∑ y ∈ cell X A x, f x y = ∑ y, ∑ x ∈ cell X A y, f x y := by
  classical
  simp only [cell,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    have r : (∀ i ∈ A, X i y = X i x) ↔ ∀ i ∈ A, X i x = X i y :=
      ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
    simp only [r]

theorem reduction (X : I → Ω → α) (p : Ω → ℝ) (A : Finset I) (f : Ω → ℝ) :
    ∑ x, mass X p A x * f x = ∑ y, p y * ∑ x ∈ cell X A y, f x := by
  simp only [mass,sum_mul,mul_sum]
  exact exchange X A (fun x y => p y * f x)

theorem empty (X : I → Ω → α) (norm : ∑ x, p x = 1) : info X p ∅ = 0 := by
  simp [info,mass,cell,norm]

end Thermal.Observation
