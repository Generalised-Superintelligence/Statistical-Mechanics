module

public import Dipolar.Radix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Tactic.Linarith

/-!
# A two-variable interpretation of the guard-bit test

Each copy of (i,j) represents one x^i y^j. Reading the same multiset
in base B at position i + m j is injective on the required rectangle
when the first degree is below m. Multisets here are proof witnesses
only. No certificate constructs a multiset with large multiplicities.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Radix
namespace Dipolar.Monomials

abbrev Bag := Multiset (ℕ × ℕ)
def box (s : Bag) (u v : ℕ) := ∀ a ∈ s, a.1 ≤ u ∧ a.2 ≤ v
def position (m : ℕ) (a : ℕ × ℕ) := a.1 + m*a.2
def read (k m : ℕ) (s : Bag) := (s.map fun a => base k ^ position m a).sum
def value (x y : ℝ) (s : Bag) := (s.map fun a => x^a.1*y^a.2).sum
def conv (s t : Bag) := (s ×ˢ t).map fun p => p.1 + p.2

variable {s t : Bag} {x y : ℝ} {k m u v a b : ℕ}

theorem box.add (p : box s u v) (q : box t a b) : box (s+t) (max u a) (max v b) := by
  intro i hi
  rcases Multiset.mem_add.mp hi with l|l
  · have := p i l;omega
  · have := q i l;omega

theorem box.conv (p : box s u v) (q : box t a b) : box (conv s t) (u+a) (v+b) := by
  intro i hi
  obtain ⟨⟨e,f⟩,h,rfl⟩ := Multiset.mem_map.mp hi
  obtain ⟨l,r⟩ := Multiset.mem_product.mp h
  exact ⟨add_le_add (p _ l).1 (q _ r).1,add_le_add (p _ l).2 (q _ r).2⟩

theorem card (s t : Bag) : (conv s t).card = s.card*t.card := by
  rw [conv,Multiset.card_map,Multiset.card_product]

theorem add (s t : Bag) (k m : ℕ) : read k m (s+t) = read k m s + read k m t := by
  rw [read,Multiset.map_add,Multiset.sum_add];rfl

theorem plus (s t : Bag) (x y : ℝ) : value x y (s+t) = value x y s + value x y t := by
  rw [value,Multiset.map_add,Multiset.sum_add];rfl

theorem eval_conv {R : Type*} [CommSemiring R] (w : ℕ × ℕ → R)
    (e : ∀ p q, w (p+q) = w p * w q) (s t : Bag) :
    ((conv s t).map w).sum = (s.map w).sum * (t.map w).sum := by
  unfold conv
  change (Multiset.map w (Multiset.map _ (s.bind fun a => t.map (Prod.mk a)))).sum = _
  simp only [Multiset.map_bind,Multiset.map_map,Function.comp_def,e,Multiset.sum_bind,
    Multiset.sum_map_mul_left,Multiset.sum_map_mul_right]

theorem product (s t : Bag) (k m : ℕ) :
    read k m (conv s t) = read k m s * read k m t := by
  apply eval_conv (fun i => base k ^ position m i)
  intro i j
  rw [← pow_add]
  simp only [position,Prod.fst_add,Prod.snd_add,mul_add]
  congr 1
  omega

theorem times (s t : Bag) (x y : ℝ) :
    value x y (conv s t) = value x y s * value x y t := by
  apply eval_conv (fun i => x^i.1 * y^i.2)
  intro i j
  simp only [Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem group {R : Type*} [CommSemiring R] (f : ℕ → R) {n : ℕ} {l : Multiset ℕ}
    (p : ∀ i ∈ l, i < n) : (l.map f).sum = ∑ i ∈ range n, (l.count i:R)* f i := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have q : a < n := p _ (Multiset.mem_cons_self _ _)
    have r := ih (fun i h => p i (Multiset.mem_cons_of_mem h))
    rw [Multiset.map_cons,Multiset.sum_cons,r]
    simp only [Multiset.count_cons,Nat.cast_add,add_mul,sum_add_distrib]
    simp [ite_mul,Finset.mem_range,q,add_comm]

theorem box.range (p : box s u v) (z : u < m) :
    ∀ i ∈ s.map (position m), i < m*(v+1) := by
  intro i hi
  obtain ⟨j,h,rfl⟩ := Multiset.mem_map.mp hi
  obtain ⟨a,b⟩ := p j h
  unfold position
  rw [Nat.mul_succ]
  have := Nat.mul_le_mul_left m b
  omega

theorem convert_read (p : box s u v) (z : u < m) (k : ℕ) :
    read k m s = pack k (m*(v+1)) (fun i => (s.map (position m)).count i) := by
  have g := group (fun i => base k^i) (p.range z)
  simpa only [Multiset.map_map,Function.comp_def,Nat.cast_id,pack,read] using g

theorem convert_value (p : box s u v) (z : u < m) (x y : ℝ) :
    value x y s =
      ∑ i ∈ range (m*(v+1)), ((s.map (position m)).count i:ℝ)*(x^(i%m)*y^(i/m)) := by
  rw [← group (fun i => x^(i%m)*y^(i/m)) (p.range z),Multiset.map_map,value]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i hi
  have a := (p i hi).1.trans_lt z
  simp only [Function.comp_apply,position,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    Nat.add_mul_div_left _ _ (show 0 < m by omega),Nat.div_eq_of_lt a,zero_add]

theorem compare (p : box s u v) (q : box t u v) (z : u < m)
    (hs : s.card < guard k) (ht : t.card < guard k)
    (g : accepts k (m*(v+1)) (read k m s) (read k m t) = true)
    (a : 0 ≤ x) (b : 0 ≤ y) : value x y t ≤ value x y s := by
  rw [convert_read p z,convert_read q z] at g
  have r := Radix.sound (fun i _ => (Multiset.count_le_card i _).trans_lt
    ((Multiset.card_map _ _).trans_lt hs)) (fun i _ => (Multiset.count_le_card i _).trans_lt
      ((Multiset.card_map _ _).trans_lt ht)) g
  rw [convert_value p z,convert_value q z]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (r i (mem_range.mp hi))) (by positivity)

end Dipolar.Monomials
