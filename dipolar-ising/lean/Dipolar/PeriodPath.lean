module

public import Dipolar.FilteredPairs

/-!
# Discrete Taylor expansion along a path of period steps

Every displacement is a bounded residue plus a list of period steps.
The affine approximation uses finitely many displacements. Each
remaining term is one mixed second difference, and there are at most
quadratically many. The construction works with signed steps.
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.FiniteFilter
open Dipolar.FilteredPairs (second)

namespace Dipolar.PeriodPath

def east (n : ℕ) : Site := (n,0)
def north (n : ℕ) : Site := (0,n)

def Move (n : ℕ) (a : Site) :=
  a = east n ∨ a = -east n ∨ a = north n ∨ a = -north n

structure Path (n : ℕ) (a : Site) where
  base : Site
  steps : List Site
  small : size base ≤ 2*n
  short : steps.length ≤ size a
  allowed : ∀ u ∈ steps, Move n u
  endpt : base + steps.sum = a

structure Pair where
  offset : Site
  first : Site
  next : Site

def pairs (a : Site) : List Site → List Pair
  | [] => []
  | u :: L => L.map (fun v => ⟨a,u,v⟩) ++ pairs (a+u) L

def linear (f : Kernel) (a : Site) (L : List Site) :=
  f a + (L.map fun u => f (a+u)-f a).sum

def sample (f : Kernel) (p : Pair) := second f p.offset p.first p.next

variable {n : ℕ} {a u : Site}

theorem opposite (m : Move n u) : Move n (-u) := by
  rcases m with rfl|rfl|rfl|rfl <;> simp [Move]

theorem length (m : Move n u) : size u = n := by
  rcases m with rfl|rfl|rfl|rfl <;> simp [size,east,north]

theorem add (a u : Site) : size (a+u) ≤ size a + size u := by
  simp only [size,Prod.fst_add,Prod.snd_add]
  omega

theorem descend (p : 0 < n) (q : 2*n < size a) :
    ∃ u, Move n u ∧ size (a-u) < size a := by
  by_cases h : (n:ℤ) ≤ a.1
  · refine ⟨east n,Or.inl rfl,?_⟩
    simp only [size,Prod.fst_sub,Prod.snd_sub,east]; omega
  by_cases g : a.1 ≤ -(n:ℤ)
  · refine ⟨-east n,Or.inr (Or.inl rfl),?_⟩
    simp only [size,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,east]; omega
  by_cases r : (n:ℤ) ≤ a.2
  · refine ⟨north n,Or.inr (Or.inr (Or.inl rfl)),?_⟩
    simp only [size,Prod.fst_sub,Prod.snd_sub,north]; omega
  · refine ⟨-north n,Or.inr (Or.inr (Or.inr rfl)),?_⟩
    unfold size at q
    simp only [size,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,north]; omega

theorem exists_path (p : 0 < n) (a : Site) : Nonempty (Path n a) := by
  by_cases h : size a ≤ 2*n
  · exact ⟨⟨a,[],h,by simp,by simp,by simp⟩⟩
  obtain ⟨u,m,r⟩ := descend p (lt_of_not_ge h)
  obtain ⟨d⟩ := exists_path p (a-u)
  refine ⟨⟨d.base,u :: d.steps,d.small,?_,?_,?_⟩⟩
  · rw [List.length_cons]; exact Nat.succ_le_of_lt (d.short.trans_lt r)
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|s
    · exact m
    · exact d.allowed _ s
  · rw [List.sum_cons,add_left_comm,d.endpt,add_sub_cancel]
termination_by size a

def path (p : 0 < n) (a : Site) : Path n a := Classical.choice (exists_path p a)

theorem count (a : Site) (L : List Site) : (pairs a L).length ≤ L.length^2 := by
  induction L generalizing a with
  | nil => simp [pairs]
  | cons u l ih =>
    rw [pairs,List.length_append,List.length_map,List.length_cons]
    nlinarith only [ih (a+u),Nat.zero_le l.length]

theorem terms (a : Site) (L : List Site) (h : ∀ u ∈ L, Move n u)
    (r : Pair) (w : r ∈ pairs a L) :
    Move n r.first ∧ Move n r.next ∧ size r.offset ≤ size a + L.length * n := by
  induction L generalizing a with
  | nil => simp [pairs] at w
  | cons u l ih =>
    have m := h u (List.mem_cons_self ..)
    have z (v) (s : v ∈ l) := h v (List.mem_cons_of_mem _ s)
    rw [pairs,List.mem_append] at w
    rcases w with w|w
    · obtain ⟨v,r,rfl⟩ := List.mem_map.mp w
      exact ⟨m,z v r,Nat.le_add_right _ _⟩
    obtain ⟨b,c,d⟩ := ih (a+u) z w
    refine ⟨b,c,d.trans ?_⟩
    rw [List.length_cons,Nat.succ_mul]
    have t := add a u
    rw [length m] at t
    omega

theorem slide (f : Kernel) (a u : Site) (L : List Site) :
    linear f (a+u) L = linear f a (u::L) +
      ((L.map fun v => (⟨a,u,v⟩ : Pair)).map (sample f)).sum := by
  induction L with
  | nil => simp [linear]
  | cons v l ih =>
    simp only [linear,List.map_cons,List.sum_cons,sample,FilteredPairs.second] at *
    linarith only [ih]

theorem expansion (f : Kernel) (a : Site) (L : List Site) :
    f (a+L.sum) = linear f a L + ((pairs a L).map (sample f)).sum := by
  induction L generalizing a with
  | nil => simp [linear,pairs]
  | cons u l ih =>
    rw [List.sum_cons,← add_assoc,ih,slide,pairs,List.map_append,List.sum_append,add_assoc]

def core (p : 0 < n) (f : Kernel) (a : Site) :=
  linear f (path p a).base (path p a).steps

def tail (p : 0 < n) (a : Site) := pairs (path p a).base (path p a).steps

theorem exact (p : 0 < n) (f : Kernel) (a : Site) :
    f a = core p f a + ((tail p a).map (sample f)).sum := by
  have h := expansion f (path p a).base (path p a).steps
  rw [(path p a).endpt] at h
  exact h

theorem short (p : 0 < n) (a : Site) :
    (tail p a).length ≤ (size a)^2 :=
  (count ..).trans (Nat.pow_le_pow_left (path p a).short _)

theorem local_core (p : 0 < n) (f g : Kernel) (same : ∀ a, size a ≤ 3*n → f a = g a)
    (a : Site) : core p f a = core p g a := by
  let d := path p a
  have r := d.small
  have e := same d.base (by omega)
  have v : (d.steps.map fun u => f (d.base+u) - f d.base) =
      d.steps.map fun u => g (d.base+u) - g d.base := by
    refine List.map_congr_left fun u h => ?_
    have q := add d.base u
    rw [length (d.allowed u h)] at q
    rw [e,same _ (by omega)]
  change linear f d.base d.steps = linear g d.base d.steps
  unfold linear
  rw [v,e]

theorem estimate (p : 0 < n) (a : Site) (r : Pair) (w : r ∈ tail p a) :
    Move n r.first ∧ Move n r.next ∧ size r.offset ≤ 2*n + size a * n := by
  obtain ⟨b,c,d⟩ := terms _ _ (path p a).allowed r w
  exact ⟨b,c,d.trans (Nat.add_le_add (path p a).small
    (Nat.mul_le_mul_right n (path p a).short))⟩

end Dipolar.PeriodPath
