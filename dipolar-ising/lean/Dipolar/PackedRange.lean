module

public import Dipolar.Packed
public import Dipolar.RadixPart
public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.Data.Multiset.Filter

/-!
# Cancellation before interval multiplication

Cancel common monomials of the numerator first. Multiplying the two
disjoint multisets by the lower and upper bounds respectively then
gives a pointwise lower polynomial on the nonnegative quadrant.
-/

@[expose] public section
open Dipolar.Monomials Dipolar.Radix
namespace Dipolar.Packed

def trim (k m : ℕ) (p : Code) : Code :=
  if p.dx < m ∧ p.size < Radix.guard k then
    ⟨RadixPart.pos k (m*(p.dy+1)) p.pos p.neg,
      RadixPart.pos k (m*(p.dy+1)) p.neg p.pos,p.size,p.dx,p.dy⟩
  else p

def lower (k m l u : ℕ) (p : Code) : Code :=
  let q := trim k m p
  ⟨l*q.pos,u*q.neg,(l+u)*q.size,q.dx,q.dy⟩

def Bounds (k m : ℕ) (x y : ℝ) (p : Code) (a : ℝ) := ∃ b ≤ a, Gives k m x y p b

variable {k m u v : ℕ} {x y a b : ℝ} {p q : Code} {s t : Bag}

theorem within (e : box s u v) (l : t ≤ s) : box t u v :=
  fun i hi => e i (Multiset.subset_of_le l hi)

theorem inverse (e : box s u v) (z : u < m) {i : ℕ × ℕ} (j : i ∈ s) :
    (position m i % m, position m i / m) = i := by
  have a := (e i j).1.trans_lt z
  simp only [position,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    Nat.add_mul_div_left _ _ (show 0 < m by omega),Nat.div_eq_of_lt a,zero_add]

theorem group_at (e : box s u v) (z : u < m) (j : ℕ) :
    (s.map (position m)).count j = s.count (j%m,j/m) := by
  have h : position m (j%m,j/m) = j := Nat.mod_add_div _ _
  by_cases c : (j%m,j/m) ∈ s
  · have a : Set.InjOn (position m) {i | i ∈ s} := by
      intro i hi l hl eq
      rw [← inverse e z hi,eq,inverse e z hl]
    simpa only [h] using Multiset.count_map_eq_count (position m) s a _ c
  · have a : j ∉ s.map (position m) := by
      intro g
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp g
      rw [inverse e z hi] at c
      exact c hi
    simp [Multiset.count_eq_zero.mpr a,Multiset.count_eq_zero.mpr c]

theorem read_pos (e : box s u v) (f : box t u v) (z : u < m)
    (hs : s.card < Radix.guard k) (ht : t.card < Radix.guard k) :
    Monomials.read k m (s-t) =
      RadixPart.pos k (m*(v+1)) (Monomials.read k m s) (Monomials.read k m t) := by
  have w := within e (Multiset.sub_le_self s t)
  rw [convert_read w z,convert_read e z,convert_read f z,
    RadixPart.correct (fun i _ => (Multiset.count_le_card i _).trans_lt
      ((Multiset.card_map _ _).trans_lt hs)) (fun i _ => (Multiset.count_le_card i _).trans_lt
        ((Multiset.card_map _ _).trans_lt ht))]
  simp only [group_at w z,group_at e z,group_at f z,Multiset.count_sub]

theorem Gives.trim (e : Gives k m x y p a) : Gives k m x y (trim k m p) a := by
  unfold Packed.trim
  split
  · rename_i h
    obtain ⟨s,t,i,j,r,e,f,rfl⟩ := e
    have hs : s.card < Radix.guard k := by omega
    have ht : t.card < Radix.guard k := by omega
    refine ⟨s-t,t-s,within i (Multiset.sub_le_self s t),within j (Multiset.sub_le_self t s),
      (add_le_add (Multiset.card_le_card (Multiset.sub_le_self s t))
        (Multiset.card_le_card (Multiset.sub_le_self t s))).trans r,?_,?_,?_⟩
    · simpa only [e,f] using read_pos i j h.1 hs ht
    · simpa only [e,f] using read_pos j i h.1 ht hs
    · have g := congrArg (value x y) (Multiset.sub_add_inter s t)
      have l := congrArg (value x y) (Multiset.sub_add_inter t s)
      rw [Multiset.inter_comm] at l
      rw [Monomials.plus] at g l
      linarith
  exact e

theorem scale (s : Bag) (n : ℕ) :
    (n • s).card = n*s.card ∧ Monomials.read k m (n • s) = n*Monomials.read k m s ∧
      value x y (n • s) = n*value x y s := by
  induction n with
  | zero => simp [Monomials.read,value]
  | succ n ih =>
    rw [succ_nsmul,Multiset.card_add,Monomials.add,Monomials.plus,ih.1,ih.2.1,ih.2.2,
      Nat.cast_succ,Nat.succ_mul,Nat.succ_mul,add_mul,one_mul]
    exact ⟨rfl,rfl,rfl⟩

theorem scale_box (e : box s u v) (n : ℕ) : box (n • s) u v := by
  induction n with
  | zero => simp [box]
  | succ n ih => simpa only [succ_nsmul,max_self] using ih.add e

theorem value_nonneg (s : Bag) (i : 0 ≤ x) (j : 0 ≤ y) : 0 ≤ value x y s := by
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp ha
  positivity

theorem Gives.lower (e : Gives k m x y p a) (i : 0 ≤ x) (j : 0 ≤ y)
    {l d : ℕ} (lo : l ≤ b) (hi : b ≤ d) : Bounds k m x y (lower k m l d p) (b*a) := by
  obtain ⟨s,t,g,h,r,m₁,m₂,rfl⟩ := e.trim
  have f := scale (x:=x) (y:=y) (k:=k) (m:=m) s l
  have w := scale (x:=x) (y:=y) (k:=k) (m:=m) t d
  refine ⟨value x y (l • s)-value x y (d • t),?_,l • s,d • t,scale_box g l,
    scale_box h d,?_,?_,?_,rfl⟩
  · rw [f.2.2,w.2.2,mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_right lo (value_nonneg _ i j))
      (mul_le_mul_of_nonneg_right hi (value_nonneg _ i j))
  · rw [f.1,w.1]
    change _ ≤ (l+d)*(Packed.trim k m p).size
    rw [add_mul]
    exact add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  · rw [f.2.1,m₁];rfl
  · rw [w.2.1,m₂];rfl

theorem Gives.bound (e : Gives k m x y p a) : Bounds k m x y p a := ⟨a,le_rfl,e⟩

theorem Bounds.add (e : Bounds k m x y p a) (f : Bounds k m x y q b) :
    Bounds k m x y (p+q) (a+b) := by
  obtain ⟨_,u,g⟩ := e
  obtain ⟨_,v,h⟩ := f
  exact ⟨_,add_le_add u v,g.add h⟩

theorem Bounds.nonneg (e : Bounds k m x y p a) (u : 0 ≤ x) (v : 0 ≤ y)
    (t : pass k m p = true) : 0 ≤ a := by
  obtain ⟨_,l,g⟩ := e
  exact (g.nonneg u v t).trans l

end Dipolar.Packed
