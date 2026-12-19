module

public import Dipolar.SecondReserve

/-!
# Completeness of the search, including arbitrarily large gaps

A fresh state after four empty columns separates two independent
sums. The proof first shows that every nonempty word costs over
half the cutoff. A second nonempty piece is then impossible.
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan Dipolar.SecondReserve
namespace Dipolar.SecondSearch

def ends : ℕ → List ℕ → Prop
  | d, [] => d ≠ 0
  | _, z :: t => z < 8 ∧ ends z t

def admissible (w : ℕ) (u : State) := u.v < w ∧ u.d < 8

variable {n : Span} {w v d a z : ℕ} {u : State} {r t : List ℕ}

theorem bill_head (n : Span) (w : ℕ) (u : State) (z : ℕ) (t : List ℕ) :
    bill n w u (z::t) = charge n w u z + bill n w (slide w u z) t := rfl

theorem after (h : admissible w u) (g : z < 8) : admissible w (slide w u z) :=
  ⟨Nat.mod_lt _ (by have := h.1;omega),g⟩

theorem reserve_bound (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (v : admissible w u) (e : ends u.d t) : reserve u.d ≤ bill n w u t := by
  induction t generalizing u with
  | nil =>
    change u.d ≠ 0 at e
    have b := boundary (w:=w) (y:=0) (u:=u) p q u.d v.2 e (.inl ⟨rfl,rfl⟩)
    simp only [reserve,beq_iff_eq,ite_eq_right e]
    unfold bill
    rw [List.nil_append,cost]
    exact b.trans (Nat.le_add_right _ _)
  | cons z t ih =>
    obtain ⟨l,s⟩ := (show z < 8 ∧ ends z t from e)
    have b := ih (after v l) s
    change reserve z ≤ _ at b
    rw [bill_head]
    by_cases h : u.d = 0 ∧ z ≠ 0
    · have a := boundary (w:=w) (y:=z) (u:=u) p q z l h.2 (.inr ⟨h.1,rfl⟩)
      simp only [reserve,beq_iff_eq] at b ⊢
      split_ifs at * <;> omega
    simp only [reserve,beq_iff_eq] at b ⊢
    split_ifs at * <;> omega

def cheapTail (n : Span) (w : ℕ) :=
  ∃ v t, v < w ∧ ends 0 t ∧ 2 * bill n w (start v) t < limit w

theorem sound (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (b : admissible w u) (h : search n w v d u r a = true)
    (m : ends u.d t) (s : a + bill n w u t ≤ limit w) :
    limit w < 2*(a + bill n w u t) ∧ (allowed n w v (r++t) = true ∨ cheapTail n w) := by
  induction d generalizing a u t r with
  | zero =>
    rw [search,decide_eq_true_eq] at h
    omega
  | succ d ih =>
    have l := reserve_bound p q b m
    rw [search,ite_eq_right (by omega : ¬ limit w < a + reserve u.d)] at h
    by_cases g : reset u = true
    · rw [ite_eq_left g,decide_eq_true_eq] at h
      have f : u = start u.v := by
        rcases u with ⟨v,a,b,c,d⟩
        simp only [reset,Bool.and_eq_true,beq_iff_eq] at g
        simp [start,g.1.1.1,g.1.1.2,g.1.2,g.2]
      refine ⟨by omega,.inr ⟨u.v,t,b.1,?_,?_⟩⟩
      · rwa [f] at m
      rw [← f];omega
    rw [ite_eq_right g,Bool.and_eq_true] at h
    rcases t with _|⟨z,t⟩
    · change u.d ≠ 0 at m
      have e := h.1
      simp only [Bool.or_eq_true,beq_iff_eq,m,Bool.and_eq_true,decide_eq_true_eq,
        false_or,not_lt.mpr s] at e
      rw [List.append_nil]
      exact ⟨e.1,.inl e.2⟩
    obtain ⟨k,x⟩ := (show z < 8 ∧ ends z t from m)
    have j := eight h.2 k
    have f := after b k
    have y := reserve_bound p q f (t:=t) x
    change reserve z ≤ _ at y
    have a' : base n w u z ≤ charge n w u z := by unfold charge;omega
    rw [bill_head] at s ⊢
    simp only [Bool.or_eq_true,decide_eq_true_eq] at j
    have z' := ih f (j.resolve_left (by omega)) x (by omega)
    simpa only [List.append_assoc,List.singleton_append,Nat.add_assoc] using z'

theorem initial (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (b : v < w) (g : check n w v = true)
    (h : z ≠ 0) (e : ends 0 (z::t)) (s : bill n w (start v) (z::t) ≤ limit w) :
    limit w < 2*bill n w (start v) (z::t) ∧
      (allowed n w v (z::t) = true ∨ cheapTail n w) := by
  obtain ⟨k,m⟩ := (show z < 8 ∧ ends z t from e)
  have a := eight g k
  simp only [Bool.or_eq_true,beq_iff_eq,h,false_or] at a
  have f : admissible w (start v) := ⟨b,show 0 < 8 by decide⟩
  exact sound p q (after f k) a m s

theorem minimum (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (g : ∀ v < w, check n w v = true) (b : v < w) (e : ends 0 t) :
    limit w < 2*bill n w (start v) t := by
  induction t generalizing v with
  | nil => exact (e rfl).elim
  | cons z t ih =>
    by_cases h : z = 0
    · subst z
      have k := ih (v:=(v+1)%w) (Nat.mod_lt _ (by omega)) (show 0 < 8 ∧ ends 0 t from e).2
      rw [bill_head,show slide w (start v) 0 = start ((v+1)%w) by rfl]
      omega
    rcases le_or_gt (bill n w (start v) (z::t)) (limit w) with l|l
    · exact (initial p q b (g v b) h e l).1
    omega

theorem classify (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (g : ∀ v < w, check n w v = true) (b : v < w)
    (h : z ≠ 0) (e : ends 0 (z::t)) (s : bill n w (start v) (z::t) ≤ limit w) :
    allowed n w v (z::t) = true := by
  refine (initial p q b (g v b) h e s).2.resolve_right ?_
  rintro ⟨i,u,c,m,a⟩
  exact not_lt.mpr (minimum p q g c m).le a

end Dipolar.SecondSearch
