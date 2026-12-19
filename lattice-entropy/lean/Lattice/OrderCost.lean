module

public import Lattice.EditWindows
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Insertion costs in a translation-invariant order
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows
namespace Lattice.OrderCost

variable {G E : Type*} [DecidableEq G] [LinearOrder E]

def past (k : G → E) (A : Finset G) (x : G) := A.filter fun y => k y < k x

omit [DecidableEq G] in
theorem outside (k : G → E) (A : Finset G) (x : G) : x ∉ past k A x := by
  simp [past]

theorem telescope (q : Finset G → ℝ) {k : G → E} (inj : Function.Injective k)
    (A : Finset G) :
    q A - q ∅ = ∑ x ∈ A, cost q (past k A x) x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|h
    · simp
    obtain ⟨x,hx,last⟩ := exists_max_image A k h
    have prev : past k A x = A.erase x := by
      ext y
      simp only [past,mem_filter,mem_erase]
      exact ⟨fun ⟨a,b⟩ => ⟨fun e => b.ne (congrArg k e),a⟩,
        fun ⟨b,a⟩ => ⟨a,lt_of_le_of_ne (last y a) (fun e => b (inj e))⟩⟩
    have eq : ∀ y ∈ A.erase x, past k (A.erase x) y = past k A y := by
      intro y hy
      unfold past
      rw [filter_erase,erase_eq_of_notMem]
      exact fun w => (not_lt.mpr (last y (mem_erase.mp hy).2)) (mem_filter.mp w).2
    rw [← sum_erase_add _ _ hx]
    have step := ih _ (erase_ssubset hx)
    rw [sum_congr rfl (fun y hy => congrArg (fun C => cost q C y) (eq y hy))] at step
    rw [← step,prev,cost,insert_erase hx]
    ring

#print axioms telescope

variable {d : Type*} [Fintype d] [LinearOrder d]
abbrev Key (d : Type*) := ℝ ×ₗ Lex (d → ℤ)

def key (φ : (d → ℤ) →+ ℝ) (x : d → ℤ) : Key d := toLex (φ x,toLex x)

omit [Fintype d] [LinearOrder d] in
theorem injective (φ : (d → ℤ) →+ ℝ) : Function.Injective (key φ) := by
  intro x y e
  exact toLex.injective (congrArg Prod.snd (toLex.injective e))

def lower (φ : (d → ℤ) →+ ℝ) := {h | key φ h < key φ 0}

theorem rooted (φ : (d → ℤ) →+ ℝ) (x h : d → ℤ) :
    key φ (x+h) < key φ x ↔ h ∈ lower φ := by
  simp only [lower,Set.mem_ofPred_eq,key,Prod.Lex.toLex_lt_toLex,map_add,map_zero,toLex_add]
  rw [show toLex x + toLex h < toLex x ↔ toLex h < toLex (0 : d → ℤ) from
    by simp]
  simp

end Lattice.OrderCost
