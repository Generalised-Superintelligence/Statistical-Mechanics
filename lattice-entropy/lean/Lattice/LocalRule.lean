module

public import Lattice.SiteChange

/-!
# Uniform approximation of a change by the nearby pattern
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange
namespace Lattice.LocalRule

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def view (x : G) (A : Finset G) := {h : G | x+h ∈ A}

def Stable (γ : Set G → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ N : Finset G,
  ∀ A C : Set G, (∀ i ∈ N, i ∈ A ↔ i ∈ C) → |γ A - γ C| ≤ ε

structure Rule (q : Finset G → ℝ) where
  γ : Set G → ℝ
  K : ℝ
  k0 : 0 ≤ K
  capped : ∀ P, |γ P| ≤ K
  finite : ∀ (A : Finset G) (x : G), x ∉ A → cost q A x = γ (view x A)
  stable : Stable γ

variable {q : Finset G → ℝ}

theorem Rule.bounded (h : Rule q) {A : Finset G} {x : G} (e : x ∉ A) :
    |cost q A x| ≤ h.K := (h.finite A x e).symm ▸ h.capped (view x A)

theorem Rule.lipschitz (h : Rule q) {A C V : Finset G} (v : changes A C V) :
    |q A - q C| ≤ V.card * h.K := by
  have t := bound (q := q) (w := fun _ => h.K)
    (fun _ _ _ _ e => h.bounded e) (fun _ => h.k0) (Finset.subset_union_left (s₂:=C))
    (Finset.subset_union_right (s₁:=A)) v
  simpa only [sum_const,nsmul_eq_mul] using t

def edge (B N : Finset G) := B.filter fun i => ¬ ∀ t ∈ N, i+t ∈ B

def penalty (B N : Finset G) (ε K : ℝ) (i : G) :=
  ε + if i ∈ edge B N then 2*K else 0

theorem penalty_nonneg (B N : Finset G) {ε K : ℝ} (e : 0 ≤ ε) (p : 0 ≤ K) (i : G) :
    0 ≤ penalty B N ε K i := by
  unfold penalty
  split <;> linarith

theorem penalty_sum (B N : Finset G) (ε K : ℝ) :
    ∑ i ∈ B, penalty B N ε K i = B.card * ε + (edge B N).card * (2*K) := by
  have h : B.filter (fun i => i ∈ edge B N) = edge B N := by
    ext i
    simp [edge]
  simp only [penalty,sum_add_distrib,← sum_filter,h,sum_const,nsmul_eq_mul]

theorem Rule.modulus (h : Rule q) {ε : ℝ} (e : 0 < ε) :
    ∃ N : Finset G, ∀ B : Finset G, ∀ i ∈ B, ∀ A C : Set G,
      (∀ t : G, i + t ∈ B → (t ∈ A ↔ t ∈ C)) →
        |h.γ A - h.γ C| ≤ penalty B N ε h.K i := by
  obtain ⟨N,hN⟩ := h.stable ε e
  refine ⟨N,?_⟩
  intro B i hi A C agree
  unfold penalty
  split
  · linarith [abs_sub (h.γ A) (h.γ C), h.capped A, h.capped C]
  · rename_i h0
    have good : ∀ t ∈ N, i+t ∈ B := by simpa [edge,hi] using h0
    rw [add_zero]
    exact hN _ _ (fun t ht => agree _ (good t ht))

#print axioms Rule.modulus

end Lattice.LocalRule
