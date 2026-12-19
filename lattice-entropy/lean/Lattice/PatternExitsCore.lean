module
public import Lattice.Pattern
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open Lattice.Crystal
namespace Lattice.PatternExits

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def exits (A : Finset G) (y : G) : Finset G := A.filter fun x => x+y ∉ A

def troublesome (A : Finset G) (y : G) (k : ℕ) (x : G) : Prop :=
  (∃ i : ℕ, i < k ∧ x-i•y ∉ A) ∨ (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x+i•y ∈ A)

def bad (A : Finset G) (y : G) (k : ℕ) : Finset G :=
  (exits A y).filter (troublesome A y k)

def good (A : Finset G) (y : G) (k : ℕ) : Finset G :=
  (exits A y).filter fun x => ¬ troublesome A y k x

theorem mem_exits {A : Finset G} {x y : G} :
    x ∈ exits A y ↔ x ∈ A ∧ x+y ∉ A := Finset.mem_filter

theorem mem_bad {A : Finset G} {x y : G} {k : ℕ} :
    x ∈ bad A y k ↔ (x ∈ A ∧ x+y ∉ A) ∧ troublesome A y k x := by
  rw [bad, Finset.mem_filter, mem_exits]

theorem mem_good {A : Finset G} {x y : G} {k : ℕ} :
    x ∈ good A y k ↔ (x ∈ A ∧ x+y ∉ A) ∧ ¬ troublesome A y k x := by
  rw [good,Finset.mem_filter,mem_exits]

theorem good_subset {A : Finset G} {x y : G} {k : ℕ}
    (hx : x ∈ good A y k) : x ∈ A := (mem_good.mp hx).1.1

theorem good_inner {A : Finset G} {x y : G} {k i : ℕ}
    (hx : x ∈ good A y k) (hi : i < k) : x-i•y ∈ A := by
  by_contra hn
  exact (mem_good.mp hx).2 (Or.inl ⟨i,hi,hn⟩)

theorem good_outer {A : Finset G} {x y : G} {k i : ℕ}
    (hx : x ∈ good A y k) (hi : 1 ≤ i) (hik : i ≤ k) : x+i•y ∉ A := by
  intro hm
  exact (mem_good.mp hx).2 (Or.inr ⟨i,hi,hik,hm⟩)

theorem card_partition (A : Finset G) (y : G) (k : ℕ) :
    (good A y k).card + (bad A y k).card = crossings A y := by
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not (s := exits A y) _

theorem good_shift_mem (A : Finset G) (y : G) (k : ℕ)
    {x : G} {i : ℕ} (hx : x ∈ good A y k) (hi : i < k) :
    x-i•y ∈ exits A (k•y) := by
  rw [mem_exits]
  refine ⟨good_inner hx hi, ?_⟩
  have e : x-i•y+k•y = x+(k-i)•y := by
    rw [sub_nsmul y hi.le]
    abel
  rw [e]
  exact good_outer (i := k-i) hx (by omega) (by omega)

theorem good_shift_injective (A : Finset G) (y : G) (k : ℕ) :
    Set.InjOn (fun p : G × ℕ => p.1-p.2•y) ↑((good A y k) ×ˢ Finset.range k) := by
  rintro ⟨x,i⟩ hp ⟨x',j⟩ hp' h
  change x-i•y = x'-j•y at h
  have hp : x ∈ good A y k ∧ i < k := by
    simpa only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] using hp
  have hp' : x' ∈ good A y k ∧ j < k := by
    simpa only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] using hp'
  have hn {x x' : G} {i j : ℕ} (hx : x ∈ good A y k) (hx' : x' ∈ good A y k)
      (hj : j < k) (hij : i < j) (he : x-i•y = x'-j•y) : False := by
    have e : x+(j-i)•y = x' := by
      rw [sub_nsmul y hij.le]
      calc
        _ = (x-i•y)+j•y := by abel
        _ = _ := by rw [he]; abel
    exact good_outer hx (by omega : 1≤j-i) (by omega : j-i ≤ k)
      (e ▸ good_subset hx')
  have hij : i=j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact hn hp.1 hp'.1 hp'.2 hij h
    · exact hn hp'.1 hp.1 hp.2 hji h.symm
  subst j
  exact Prod.ext (sub_left_injective h) rfl

theorem good_exits_bound (A : Finset G) (y : G) (k : ℕ) :
    k*(good A y k).card ≤ crossings A (k•y) := by
  have h : Set.MapsTo (fun p : G × ℕ => p.1-p.2•y)
      ↑((good A y k) ×ˢ Finset.range k) ↑(exits A (k•y)) := by
    rintro ⟨x,i⟩ hp
    have hx : x ∈ good A y k ∧ i < k := by
      simpa only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] using hp
    exact good_shift_mem A y k hx.1 hx.2
  have hcard := Finset.card_le_card_of_injOn _ h (good_shift_injective A y k)
  simpa [Finset.card_product,Finset.card_range,mul_comm,crossings,exits] using hcard

theorem exits_bound (A : Finset G) (y : G) (k : ℕ) :
    k*crossings A y ≤ crossings A (k•y)+k*(bad A y k).card := by
  rw [← card_partition A y k, Nat.mul_add]
  exact Nat.add_le_add_right (good_exits_bound A y k) _

end Lattice.PatternExits
