module

public import Dipolar.StripeCell

/-!
# Counting the distinct periodic stripe configurations

Equality of samples fixes the orientation by the anti-period.
The first sign and the location of the following wall then fix
the two components of the phase.
-/

@[expose] public section
noncomputable section
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.StripeGeometry
open Dipolar.StripePeriod Dipolar.AxialSum
open Dipolar.Board (Phase rotate coord)
open Dipolar.UniformRun (first)

namespace Dipolar.StripeCounting

variable {k l : ℕ} (p : 0 < k)

def patterns := Set.range (fun a : Bool × Phase k => sample p a.1 a.2)

theorem mem {x : Config} : x ∈ patterns p ↔ ∃ v y, x = sample p v y := by
  constructor
  · rintro ⟨⟨v,y⟩,rfl⟩;exact ⟨v,y,rfl⟩
  · rintro ⟨v,y,rfl⟩;exact ⟨(v,y),rfl⟩

theorem orient {v w : Bool} {y z : Phase k}
    (e : sample p v y = sample p w z) : v = w := by
  by_contra h
  have a : coord w (along v k) = 0 := by cases v <;> cases w <;> first | rfl | contradiction
  have t := anti p v y 0
  rw [zero_add,e] at t
  have b : spin (along v k) (sample p w z) = spin 0 (sample p w z) := by
    have g : coord w 0 = 0 := by cases w <;> rfl
    simp only [spin,sample,a,g]
  rw [b] at t
  unfold spin at t
  split at t <;> norm_num at t

theorem trace (v : Bool) (i : Fin k) (b : Bool) (j : ℕ) :
    sample p v (i,b) (along v j) = ((rotate p ^ (j+i.val)) (first p,b)).2 := by
  rw [sample,coord_along,zpow_natCast,pow_add,Equiv.Perm.mul_apply,start p _ i.isLt]

theorem order (v : Bool) (i j : Fin k) (b : Bool)
    (e : sample p v (i,b) = sample p v (j,b)) : i ≤ j := by
  by_contra! h
  have f : j.val < i.val := h
  have a := congrFun e (along v (↑(k-i.val:ℕ)))
  rw [trace,trace,Nat.sub_add_cancel i.isLt.le,Board.full_turn,
    start p _ (by omega : k-i.val+j.val < k)] at a
  cases b <;> contradiction

theorem phase {v : Bool} {y z : Phase k}
    (e : sample p v y = sample p v z) : y = z := by
  obtain ⟨i,b⟩ := y
  obtain ⟨j,c⟩ := z
  have f : b = c := by
    have t := congrFun e (along v 0)
    simpa only [sample,coord_along,zpow_zero,Equiv.Perm.one_apply] using t
  subst c
  rw [le_antisymm (order p v i j b e) (order p v j i b e.symm)]

theorem distinct :
    Function.Injective (fun a : Bool × Phase k => sample p a.1 a.2) := by
  rintro ⟨v,y⟩ ⟨w,z⟩ e
  obtain rfl := orient p e
  obtain rfl := phase p e
  rfl

theorem count : (patterns p).ncard = 4*k := by
  rw [patterns,Set.ncard_range_of_injective (distinct p),Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem disjoint (q : 0 < l) (e : k ≠ l) : Disjoint (patterns p) (patterns q) := by
  rw [Set.disjoint_left]
  intro x i j
  obtain ⟨v,y,rfl⟩ := (mem p).mp i
  obtain ⟨w,z,t⟩ := (mem q).mp j
  have r : 2*k ∣ 2*l-1+1 := by
    apply necessary p v y (x:=sample q w z)
    rw [t]
    exact valid q (by simp [Nat.sub_add_cancel (by omega : 1 ≤ 2*l)]) w z
  have s : 2*l ∣ 2*k-1+1 := by
    apply necessary q w z (x:=sample p v y)
    rw [← t]
    exact valid p (by simp [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]) v y
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*l)] at r
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at s
  exact e (Nat.dvd_antisymm (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) r)
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) s))

theorem consecutive : (patterns p ∪ patterns (Nat.succ_pos k)).ncard = 4*k + 4*(k+1) := by
  rw [Set.ncard_union_eq (disjoint p (Nat.succ_pos k) (by omega)) (Set.finite_range _)
    (Set.finite_range _),count,count]

end Dipolar.StripeCounting
