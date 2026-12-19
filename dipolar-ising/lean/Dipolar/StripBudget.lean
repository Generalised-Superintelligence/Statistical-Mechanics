module

public import Dipolar.StripMargins

/-!
# At most one interior transition

There is a budget of 1920 units. Once the outer two rows at
each end have been paid for, two interior transitions would
require 480 units where at most 440 remain.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.StripeStrip Dipolar.StripMargins
open scoped Classical
namespace Dipolar.StripBudget

def localPart (W : Window) (f : ℤ → Mask) (j : ℤ) := inside W (f (j-1)) (f j) (f (j+1))
def bondPart (W : Window) (f : ℤ → Mask) (j : ℤ) := joint W (f j) (f (j+1))

def budget (W : Window) (f : ℤ → Mask) := ∀ A : Finset ℤ, ∑ i ∈ A, layer W f i ≤ 1920

structure Span (W : Window) (f : ℤ → Mask) (l r : ℤ) : Prop where
  cost : budget W f
  pad : ∀ i, fits W (f i)
  before : ∀ i, i < l → f i = empty
  after : ∀ i, r < i → f i = empty

variable {W : Window} {f : ℤ → Mask} {l r : ℤ}

theorem spend (g : budget W f) (A B : Finset ℤ) :
    (∑ i ∈ A, localPart W f i) + ∑ i ∈ B, bondPart W f i ≤ 1920 := by
  have t := g (A ∪ B)
  simp only [layer,stepCost,sum_add_distrib] at t
  apply le_trans _ t
  exact add_le_add (sum_le_sum_of_subset (subset_union_left))
    (sum_le_sum_of_subset (subset_union_right))

theorem exterior (g : Span W f l r) (d : l+3 ≤ r) {A B : Finset ℤ}
    (u : ∀ i ∈ A, l < i ∧ i < r) (v : ∀ j ∈ B, l < j ∧ j+1 < r) :
    outer W (f l) (f (l+1)) + outer W (f r) (f (r-1)) +
      (∑ i ∈ A, localPart W f i) + ∑ j ∈ B, bondPart W f j ≤ 1920 := by
  have a (i : ℤ) (h : i ≤ l ∨ r ≤ i) : i ∉ A :=
    fun k => by have := u i k; omega
  have b (i : ℤ) (h : i ≤ l ∨ r ≤ i+1) : i ∉ B :=
    fun k => by have := v i k; omega
  have t := spend g.cost (insert (l-1) (insert l (insert r (insert (r+1) A))))
    (insert (l-1) (insert l (insert (r-1) (insert r B))))
  rw [sum_insert (by simp only [mem_insert,a (l-1) (by omega),or_false]; omega),
    sum_insert (by simp only [mem_insert,a l (by omega),or_false]; omega),
    sum_insert (by simp only [mem_insert,a r (by omega),or_false]; omega),
    sum_insert (a _ (by omega)),
    sum_insert (by simp only [mem_insert,b (l-1) (by omega),or_false]; omega),
    sum_insert (by simp only [mem_insert,b l (by omega),or_false]; omega),
    sum_insert (by simp only [mem_insert,b (r-1) (by omega),or_false]; omega),
    sum_insert (b _ (by omega))] at t
  simp only [localPart,bondPart,sub_add_cancel,add_sub_cancel_right,
    g.before (l-1) (by omega),g.before (l-1-1) (by omega),
    g.after (r+1) (by omega),g.after (r+1+1) (by omega)] at t
  rw [inner_rev W (f r) empty empty,inner_rev W (f (r-1)) (f r) empty,
    joint_rev W (f r) empty,joint_rev W (f (r-1)) (f r)] at t
  simp only [outer,stepCost,localPart,bondPart]
  omega

theorem unique (g : Span W f l r) (a : f l ≠ empty) (b : f r ≠ empty)
    {i j : ℤ} (p : l < i) (q : i+1 < r) (t : l < j) (v : j+1 < r)
    (e : f i ≠ f (i+1)) (h : f j ≠ f (j+1)) : i = j := by
  by_contra k
  have s := exterior g (by omega) (A := ∅) (B := {i,j}) (by simp)
    (by simp only [mem_insert,mem_singleton]; rintro _ (rfl|rfl) <;> omega)
  rw [sum_insert (by simpa using k),sum_singleton] at s
  simp only [bondPart,sum_empty] at s
  have := boundary (g.pad l) (g.pad (l+1)) a
  have := boundary (g.pad r) (g.pad (r-1)) b
  have := transition (g.pad i) (g.pad (i+1)) e
  have := transition (g.pad j) (g.pad (j+1)) h
  omega

end Dipolar.StripBudget
