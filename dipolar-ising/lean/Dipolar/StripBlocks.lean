module

public import Dipolar.StripBudget

/-!
# Four rows with two variable lengths

The outer rows are kept. The two interior runs may be the same.
A change of height at most four is padded with empty rows at the
end. A taller change has nonempty first and last rows.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.StripeStrip Dipolar.StripMargins
open Dipolar.StripBudget
open scoped Classical
namespace Dipolar.StripBlocks

structure Runs (W : Window) (f : ℤ → Mask) (l k r : ℤ) : Prop extends Span W f l r where
  left : l+2 ≤ k
  right : k < r
  first : ∀ i, l < i → i < k → f i = f (l+1)
  second : ∀ i, k ≤ i → i < r → f i = f (r-1)
  start : f l ≠ empty
  last : l+3 < r → f r ≠ empty

variable {W : Window} {f : ℤ → Mask} {l k r : ℤ}

theorem flat (g : ℤ → Mask) {i j : ℤ} (p : i ≤ j)
    (h : ∀ t, i ≤ t → t < j → g t = g (t+1)) : g j = g i := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = i+n := ⟨(j-i).toNat,by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← h _ (by omega) (by omega)]
    exact ih (by omega) (fun t a b => h t a (by omega))

theorem runs (g : Span W f l r) (d : l+3 ≤ r) (a : f l ≠ empty)
    (b : l+3 < r → f r ≠ empty) : ∃ k : ℤ, Runs W f l k r := by
  have ex : ∃ k : ℤ, l+2 ≤ k ∧ k < r ∧ ∀ i, l < i → i+1 < r → f i ≠ f (i+1) → i+1 = k := by
    by_cases t : l+3 < r
    · by_cases u : ∃ i, l < i ∧ i+1 < r ∧ f i ≠ f (i+1)
      · obtain ⟨i,h,v,e⟩ := u
        refine ⟨i+1,by omega,v,fun j p q w => ?_⟩
        rw [StripBudget.unique g a (b t) p q h v w e]
      exact ⟨l+2,by omega,by omega,fun i h v e => False.elim (u ⟨i,h,v,e⟩)⟩
    refine ⟨l+2,by omega,by omega,?_⟩
    intros
    omega
  obtain ⟨k,h,v,e⟩ := ex
  refine ⟨k,g,h,v,?_,?_,a,b⟩
  · intro i p q
    refine flat f (by omega) ?_
    intro j t m
    by_contra w
    have := e j (by omega) (by omega) w
    omega
  intro i p q
  refine (flat f (by omega) ?_).symm
  intro j t m
  by_contra w
  have := e j (by omega) (by omega) w
  omega

def flank (W : Window) (a b c : Mask) (t : Bool) :=
  outer W a b +
  if t then inside W a b b + inside W b b c else inside W a b c

def total (W : Window) (a b c d : Mask) (p q : Bool) :=
  flank W a b c p + joint W b c + flank W d c b q

def ends (i j : ℤ) : Finset ℤ := {i,j}

theorem endpoint {i j : ℤ} (g : ℤ → ℕ) (a : i ≤ j) :
    (∑ k ∈ ends i j, g k) = if i < j then g i + g j else g i := by
  rcases a.eq_or_lt with rfl|h
  · simp [ends]
  rw [ends,ite_eq_left h,sum_insert (by simpa using h.ne),sum_singleton]

theorem top (g : Runs W f l k r) :
    flank W (f l) (f (l+1)) (f (r-1)) (decide (l+2 < k)) =
      outer W (f l) (f (l+1)) + ∑ i ∈ ends (l+1) (k-1), localPart W f i := by
  have u := g.left
  have v := g.right
  rw [flank,endpoint _ (by omega)]
  by_cases p : l+2 < k
  · rw [ite_eq_left (by simpa using p),ite_eq_left (by omega)]
    simp only [localPart,add_sub_cancel_right,sub_add_cancel]
    rw [g.first (l+1+1) (by omega) (by omega),g.first (k-1) (by omega) (by omega),
      g.first (k-1-1) (by omega) (by omega),g.second k le_rfl v]
  rw [ite_eq_right (by simpa using p),ite_eq_right (by omega)]
  simp only [localPart,add_sub_cancel_right]
  rw [g.second (l+1+1) (by omega) (by omega)]

theorem bottom (g : Runs W f l k r) :
    flank W (f r) (f (r-1)) (f (l+1)) (decide (k+1 < r)) =
      outer W (f r) (f (r-1)) + ∑ i ∈ ends k (r-1), localPart W f i := by
  have u := g.left
  have v := g.right
  rw [flank,endpoint _ (by omega)]
  by_cases p : k+1 < r
  · rw [ite_eq_left (by simpa using p),ite_eq_left (by omega)]
    simp only [localPart,sub_add_cancel]
    rw [g.second k le_rfl v,g.second (k+1) (by omega) (by omega),
      g.second (r-1-1) (by omega) (by omega),g.first (k-1) (by omega) (by omega),
      inner_rev W (f r) (f (r-1)) (f (r-1)),inner_rev W (f (r-1)) (f (r-1)) (f (l+1)),
      add_comm (inside ..)]
  rw [ite_eq_right (by simpa using p),ite_eq_right (by omega)]
  unfold localPart
  rw [g.first (k-1) (by omega) (by omega),g.second k le_rfl v,
    show k+1 = r by omega,inner_rev]

theorem compress (g : Runs W f l k r) :
    total W (f l) (f (l+1)) (f (r-1)) (f r) (decide (l+2 < k)) (decide (k+1 < r)) ≤ 1920 := by
  have u := g.left
  have v := g.right
  have b := exterior g.toSpan (by omega)
    (A := ends (l+1) (k-1) ∪ ends k (r-1)) (B := {k-1})
    (by simp only [ends,mem_union,mem_insert,mem_singleton]; intros; omega)
    (by simp only [mem_singleton]; intros; omega)
  rw [sum_union (by rw [disjoint_left]; simp only [ends,mem_insert,mem_singleton]; intros; omega),
    sum_singleton,bondPart,sub_add_cancel,g.first (k-1) (by omega) (by omega),g.second k le_rfl v] at b
  rw [total,top g,bottom g]
  omega

end Dipolar.StripBlocks
