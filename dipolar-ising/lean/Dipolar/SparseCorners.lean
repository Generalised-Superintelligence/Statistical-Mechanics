module

public import Dipolar.SquareCharge

/-!
# Small support of a mixed difference

An array of finite support whose mixed first difference has fewer
than six nonzero entries is constant on a rectangle and zero outside.
Each nonzero column difference forces two corners. The extreme
columns already provide two such differences, leaving no room for a
third. The same argument applies in the other direction.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel
open scoped Classical
namespace Dipolar.SparseCorners

abbrev Array2 := ℤ → ℤ → ℝ

def mixed (u : Array2) (i j : ℤ) := (u i j - u (i+1) j) - (u i (j+1) - u (i+1) (j+1))

def sparse (u : Array2) := ∀ A : Finset Site,
    (∀ a ∈ A, mixed u a.1 a.2 ≠ 0) → A.card < 6

def limited (u : Array2) (S T : Finset ℤ) := ∀ i j, u i j ≠ 0 → i ∈ S ∧ j ∈ T

variable {u : Array2} {S T : Finset ℤ} {i j k : ℤ}

theorem swap (h : sparse u) : sparse (fun i j => u j i) := by
  intro A a
  rw [← card_image_of_injective A (Equiv.prodComm ℤ ℤ).injective]
  apply h
  intro p v
  obtain ⟨x,w,rfl⟩ := mem_image.mp v
  have r := a x w
  change mixed u x.2 x.1 ≠ 0
  unfold mixed at r ⊢
  exact fun e => r (by linarith only [e])

theorem endpoints {α : Type} [Zero α] (f : ℤ → α) (fin : ∀ i, f i ≠ 0 → i ∈ S)
    (p : ∃ i, f i ≠ 0) :
    ∃ a b, a ≤ b ∧ f a ≠ 0 ∧ f b ≠ 0 ∧ ∀ i, f i ≠ 0 → i ∈ Icc a b := by
  let L := S.filter (fun i => f i ≠ 0)
  have e (i : ℤ) : i ∈ L ↔ f i ≠ 0 :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨fin i h,h⟩⟩
  obtain ⟨i,t⟩ := p
  have v : L.Nonempty := ⟨i,(e i).mpr t⟩
  refine ⟨L.min' v,L.max' v,min'_le _ _ (max'_mem L v),
    (e _).mp (min'_mem L v),(e _).mp (max'_mem L v),fun k h => mem_Icc.mpr ?_⟩
  exact ⟨min'_le _ _ ((e k).mpr h),le_max' _ _ ((e k).mpr h)⟩

theorem pair (f : limited u S T) (e : u i ≠ u (i+1)) :
    ∃ a b : ℤ, a ≠ b ∧ mixed u i a ≠ 0 ∧ mixed u i b ≠ 0 := by
  let d := fun j => u i j - u (i+1) j
  have v (j : ℤ) (h : d j ≠ 0) : j ∈ T := by
    by_cases z : u i j = 0
    · exact (f (i+1) j (fun r => h (by simp [d,z,r]))).2
    exact (f i j z).2
  obtain ⟨j,h⟩ := Function.ne_iff.mp e
  obtain ⟨a,b,w,l,r,g⟩ := endpoints d v ⟨j,sub_ne_zero.mpr h⟩
  have x : d (a-1) = 0 := by
    by_contra s
    have := mem_Icc.mp (g _ s)
    omega
  have y : d (b+1) = 0 := by
    by_contra s
    have := mem_Icc.mp (g _ s)
    omega
  refine ⟨a-1,b,by omega,?_,?_⟩
  · change d (a-1) - d (a-1+1) ≠ 0
    simpa [x] using l
  · change d b - d (b+1) ≠ 0
    simpa [y] using r

theorem three (f : limited u S T) (s : sparse u) (v : i < j) (w : j < k)
    (l : u i ≠ u (i+1)) (r : u k ≠ u (k+1)) : u j = u (j+1) := by
  by_contra e
  obtain ⟨a,b,p,ha,hb⟩ := pair f l
  obtain ⟨c,d,q,hc,hd⟩ := pair f e
  obtain ⟨t,z,g,ht,hz⟩ := pair f r
  have h := s {(i,a),(i,b),(j,c),(j,d),(k,t),(k,z)} (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  simp [card_insert_of_notMem,p,q,g,v.ne,w.ne,(v.trans w).ne] at h

theorem run (f : limited u S T) (s : sparse u) (nz : ∃ i j, u i j ≠ 0) :
    ∃ a b, a ≤ b ∧ u a ≠ 0 ∧ ∀ i, u i = if i ∈ Icc a b then u a else 0 := by
  have fin (i : ℤ) (h : u i ≠ 0) : i ∈ S := by
    obtain ⟨j,v⟩ := Function.ne_iff.mp h
    exact (f i j v).1
  have p : ∃ i, u i ≠ 0 := by
    obtain ⟨i,j,e⟩ := nz
    exact ⟨i,Function.ne_iff.mpr ⟨j,e⟩⟩
  obtain ⟨a,b,w,l,r,g⟩ := endpoints u fin p
  have o (k : ℤ) (m : k ∉ Icc a b) : u k = 0 := by_contra fun v => m (g k v)
  have x : u (a-1) ≠ u (a-1+1) := by
    rw [o _ (by simp),sub_add_cancel]
    exact l.symm
  have y : u b ≠ u (b+1) := by rw [o (b+1) (by simp)]; exact r
  have at_step (n : ℕ) (e : a+n ≤ b) : u (a+n) = u a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,← three f s (by omega) (by omega) x y]
      exact ih (by omega)
  refine ⟨a,b,w,l,fun i => ?_⟩
  split
  · next h =>
      have v := mem_Icc.mp h
      have d : a+((i-a).toNat:ℤ) = i := by omega
      exact d ▸ at_step (i-a).toNat (by omega)
  · next h => exact o i h

theorem rectangle (f : limited u S T) (s : sparse u) (nz : ∃ i j, u i j ≠ 0) :
    ∃ a b : Site, a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ u a.1 a.2 ≠ 0 ∧
      ∀ i j, u i j = if (i,j) ∈ Icc a.1 b.1 ×ˢ Icc a.2 b.2 then u a.1 a.2 else 0 := by
  obtain ⟨a,b,h,q,e⟩ := run f s nz
  have v : limited (fun i j => u j i) T S := fun i j r => (f j i r).symm
  obtain ⟨c,d,k,_,g⟩ := run v (swap s) (by
    obtain ⟨i,j,t⟩ := nz
    exact ⟨j,i,t⟩)
  have y (i j : ℤ) : u i j = if j ∈ Icc c d then u i c else 0 := by
    have l := congrFun (g j) i
    split_ifs at l ⊢ <;> exact l
  have r : u a c ≠ 0 := by
    intro z
    exact q (funext fun j => by rw [y,z]; simp)
  refine ⟨(a,c),(b,d),h,k,r,fun i j => ?_⟩
  simp only [mem_product]
  rw [e i]
  by_cases m : i ∈ Icc a b
  · rw [ite_eq_left m, y a j]
    simp only [m,true_and]
  · simp [m]

end Dipolar.SparseCorners
