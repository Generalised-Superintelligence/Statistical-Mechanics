module

public import Lattice.TiedLayer

/-!
# Comparing a partially sampled window with a complete prefix
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows Lattice.OrderCost
open Lattice.FejerSymbol (box)
open Lattice.OrderBulk
open Lattice.TiedLayer
namespace Lattice.WindowCharge

variable {d : Type*} [Fintype d] [LinearOrder d]
variable {q : Finset (d → ℤ) → ℝ}
variable {B A C V : Finset (d → ℤ)} {z : d → ℤ}
variable {φ : (d → ℤ) →+ ℝ} {c t : ℝ} {w : (d → ℤ) → ℝ}

/-- A complete prefix of the window has one coefficient for each site.
These coefficients are small away from the faces of the window. -/
def coeff (q : Finset (d → ℤ) → ℝ) (B : Finset (d → ℤ)) (z : d → ℤ)
    (φ : (d → ℤ) →+ ℝ) (x : d → ℤ) :=
  cost q (past (key φ) (frame B z) x) x

theorem coeff_bound (r : Rule q) (zero : r.γ (lower φ) = 0)
    (env : Controls r.γ B w) {x : d → ℤ} (hx : x-z ∈ B) :
    |coeff q B z φ x| ≤ w (x-z) := by
  rw [coeff,r.finite _ _ (outside _ _ _)]
  have p : ∀ t, x-z+t ∈ B → t+x ∈ frame B z := by
    intro t ht
    rwa [mem_frame,show t+x-z = x-z+t by abel]
  have u := env _ hx (view x (past (key φ) (frame B z) x)) (lower φ)
    (fun h hh => past_pattern φ ((add_comm h x) ▸ p h hh))
  rwa [zero,sub_zero] at u

theorem split (s : Cut B z φ c A) (q : Finset (d → ℤ) → ℝ) :
    q A - q ∅ = (∑ x ∈ A \ level φ c A, coeff q B z φ x) +
      ∑ x ∈ level φ c A, cost q (past (key φ) A x) x := by
  rw [telescope q (injective φ)]
  have sub : level φ c A ⊆ A := filter_subset _ _
  rw [← sum_sdiff sub]
  congr 1
  apply sum_congr rfl
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  have p : φ x < c := lt_of_le_of_ne (s.top x a) (fun e => b (mem_filter.mpr ⟨a,e⟩))
  rw [s.before p]
  rfl

theorem prefix_difference (r : Rule q) (zero : r.γ (lower φ) = 0)
    (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (s : Cut B z φ c A) (u : Cut B z φ t C)
    (inside : level φ c A ⊆ V) (agree : changes A C V) :
    |(∑ x ∈ A \ level φ c A, coeff q B z φ x) - ∑ x ∈ C, coeff q B z φ x| ≤
      ∑ x ∈ V, w (x-z) := by
  refine SiteChange.bound (q := fun S => ∑ x ∈ S, coeff q B z φ x)
    (F := frame B z) (w := fun x => w (x-z)) ?_ (fun _ => p _) ?_ ?_ ?_
  · intro x hx D _ xd
    simp only [cost,sum_insert xd,add_sub_cancel_right]
    exact coeff_bound r zero env (mem_frame.mp hx)
  · exact fun x hx => mem_frame.mpr (s.inside _ (mem_sdiff.mp hx).1)
  · exact fun x hx => mem_frame.mpr (u.inside _ hx)
  · intro x hx
    exact ⟨fun a => (agree x hx).mp (mem_sdiff.mp a).1,fun b =>
      mem_sdiff.mpr ⟨(agree x hx).mpr b, fun k => hx (inside k)⟩⟩

theorem level_estimate (r : Rule q) (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (s : Cut B z φ c A) (inside : level φ c A ⊆ V) :
    |(∑ x ∈ level φ c A, cost q (past (key φ) A x) x) -
        charge r.γ φ (level φ c A)| ≤ ∑ x ∈ V, w (x-z) := by
  rw [charge,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inside
    (f := fun x => w (x-z)) (fun _ _ _ => p _))
  apply sum_le_sum
  intro x hx
  rcases mem_filter.mp hx with ⟨a,e⟩
  rw [r.finite _ _ (outside _ _ _)]
  exact env _ (s.inside x a) _ _ (fun _ ht => s.at_top e ht)

/-- All contributions far from the threshold cancel. Sites on the
threshold can have any occupancy pattern. -/
theorem difference (r : Rule q) (zero : r.γ (lower φ) = 0)
    (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (s : Cut B z φ c A) (u : Cut B z φ t C) (full : level φ t C = ∅)
    (inside : level φ c A ⊆ V) (agree : changes A C V) :
    |q A - q C - charge r.γ φ (level φ c A)| ≤ 2 * ∑ x ∈ V, w (x-z) := by
  have e := prefix_difference r zero env p s u inside agree
  have f := level_estimate r env p s inside
  have h := split s q
  have k := split u q
  rw [full,sdiff_empty,sum_empty,add_zero] at k
  rw [abs_le] at e f ⊢
  constructor <;> linarith

#print axioms difference

end Lattice.WindowCharge
