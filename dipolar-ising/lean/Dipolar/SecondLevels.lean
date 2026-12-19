module

public import Dipolar.SecondJumps

/-!
# A three-bit representation of every candidate
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Finset Dipolar.PlaneKernel
open Dipolar.StripeStrip (Mask row)
open Dipolar.SecondBudget (cheap)
open scoped Classical
namespace Dipolar.SecondLevels

structure Span where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq, Repr

def height (n : Span) := n.a+n.b+n.c
def positive (n : Span) := 0 < n.a ∧ 0 < n.b ∧ 0 < n.c
def short (n : Span) := n.a ≤ 4 ∧ n.b ≤ 4 ∧ n.c ≤ 4

def bit (z k : ℕ) := ((z >>> k) &&& 1) == 1
def pack (a b c : Bool) := a.toNat + 2*b.toNat + 4*c.toNat
def flag (n : Span) (t : ℤ) (z : ℕ) : Bool :=
  if t < 0 then false else if t < n.a then bit z 0 else if t < (n.a:ℤ)+n.b then bit z 1
  else if t < (n.a:ℤ)+n.b+n.c then bit z 2 else false

def encodes (n : Span) (l : ℤ) (f : ℤ → ℕ) (A : Finset Site) :=
  ∀ i j : ℤ, (i,l+j) ∈ A ↔ flag n j (f i) = true

def bounded (f : ℤ → ℕ) := ∀ i, f i < 8

theorem bits (a b c : Bool) :
    bit (pack a b c) 0 = a ∧ bit (pack a b c) 1 = b ∧ bit (pack a b c) 2 = c ∧
      pack a b c < 8 ∧ (pack a b c = 0 ↔ a = false ∧ b = false ∧ c = false) := by
  cases a <;> cases b <;> cases c <;> decide

variable {A : Finset Site} {l r : ℤ} {n : Span} {f : ℤ → ℕ}

theorem cuts (h : l ≤ r) (S : Finset ℤ) (s : S ⊆ Ico l r) (c : S.card ≤ 2) :
    ∃ a b t : ℤ, l ≤ a ∧ a < b ∧ b < t ∧ r ≤ t ∧
      ∀ j : ℤ, j ∈ S ∨ (r ≤ j ∧ j < t) → j = a ∨ j = b := by
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with e|e|e
  · refine ⟨r,r+1,r+2,h,by omega,by omega,by omega,?_⟩
    rw [card_eq_zero.mp e]
    simp;omega
  · obtain ⟨a,rfl⟩ := card_eq_one.mp e
    obtain ⟨u,v⟩ := mem_Ico.mp (s (mem_singleton_self a))
    refine ⟨a,r,r+1,u,v,by omega,by omega,?_⟩
    simp;omega
  · obtain ⟨a,b,u,rfl⟩ := card_eq_two.mp e
    have v := (mem_Ico.mp (s (mem_insert_self a {b})))
    have w := (mem_Ico.mp (s (mem_insert_of_mem (mem_singleton_self b))))
    refine ⟨min a b,max a b,r,by omega,by omega,by omega,le_rfl,?_⟩
    simp;omega

theorem representation {w : ℕ} (v : w = 2 ∨ w = 3) (p : A.Nonempty) (c : cheap w A) :
    ∃ n l f, positive n ∧ bounded f ∧ encodes n l f A := by
  obtain ⟨l,r,h,q,u⟩ := SecondJumps.interior v p c
  obtain ⟨a,b,t,al,ab,bt,rt,jumps⟩ := cuts h _ (filter_subset ..) u
  let m : Span := ⟨(a+1-l).toNat,(b-a).toNat,(t-b).toNat⟩
  let g := fun i => pack (row A l i) (row A (a+1) i) (row A (b+1) i)
  have d (j : ℤ) (x : l ≤ j) (z : j < t) (e : j ≠ a) (k : j ≠ b) :
      row A j = row A (j+1) := by
    by_contra w
    have i := jumps j (by
      rcases lt_or_ge j r with b'|b'
      · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨x,b'⟩,w⟩)
      exact .inr ⟨b',z⟩)
    omega
  have y (j i : ℤ) (e : l ≤ i) (k : j ≤ t) (a' : i ≤ j)
      (s₁ : j ≤ a ∨ a < i) (s₂ : j ≤ b ∨ b < i) :
      (row A j) = row A i :=
    StripBlocks.flat _ a' (fun z f g => d z (by omega) (by omega) (by omega) (by omega))
  have j (i z : ℤ) : (i,z) ∈ A ↔ row A z i = true := by simp [row]
  refine ⟨m,l,g,by unfold positive m;dsimp;omega,fun i => (bits ..).2.2.2.1,?_⟩
  intro i k
  simp only [flag,m,g,(bits ..).1,(bits ..).2.1,(bits ..).2.2.1]
  split_ifs
  · simp only [iff_false]
    exact fun e => (not_le.mpr (by omega : l+k < l)) (q _ e).1
  · rw [j,y _ l le_rfl (by omega) (by omega) (by omega) (by omega)]
  · rw [j,y _ (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [j,y _ (b+1) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [iff_false]
  exact fun e => (not_le.mpr (by omega : r < l+k)) (q _ e).2

theorem blank (n : Span) (t : ℤ) : flag n t 0 = false := by
  unfold flag;split_ifs <;> decide

theorem support (p : positive n) (b : bounded f) (a : encodes n l f A) (i : ℤ) :
    f i ≠ 0 ↔ ∃ j : ℤ, (i,j) ∈ A := by
  constructor
  · intro h
    by_contra! u
    have v (k : ℤ) : flag n k (f i) = false := by simpa using mt (a i k).mpr (u (l+k))
    have x := v 0
    have y := v n.a
    have z := v ((n.a:ℤ)+n.b)
    unfold positive at p
    unfold flag at x y z
    have r : bit (f i) 0 = false ∧ bit (f i) 1 = false ∧ bit (f i) 2 = false := by
      rw [ite_eq_right (by omega),ite_eq_left (by omega)] at x
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)] at y
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)] at z
      exact ⟨x,y,z⟩
    have k : ∀ m : ℕ, m < 8 → bit m 0 = false → bit m 1 = false → bit m 2 = false → m = 0 := by
      intro m hm;interval_cases m <;> decide
    exact h (k _ (b i) r.1 r.2.1 r.2.2)
  · rintro ⟨j,e⟩ g
    have t := (a i (j-l)).mp (by rwa [add_sub_cancel])
    rw [g,blank] at t
    contradiction

end Dipolar.SecondLevels
