module
public import Lattice.PatternExitsCore
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace Lattice.PatternExits

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def spread (A : Finset G) (y : G) (k : ℕ) : Finset G :=
  (bad A y k).biUnion fun x => (Finset.range k).image (fun i => x+i•y)

theorem mem_spread {A : Finset G} {y p : G} {k : ℕ} :
    p ∈ spread A y k ↔ ∃ x ∈ bad A y k, ∃ i : ℕ, i < k ∧ x+i•y=p := by
  simp [spread,Finset.mem_biUnion,Finset.mem_image]

def spreadPairs (A : Finset G) (y : G) (k : ℕ) : Finset (G × ℕ) :=
  bad A y k ×ˢ Finset.range k

def spreadMap (y : G) (p : G × ℕ) := p.1+p.2•y

def spreadFiber (A : Finset G) (y : G) (k : ℕ) (m : G) : Finset (G × ℕ) :=
  (spreadPairs A y k).filter fun p => spreadMap y p = m

theorem mem_spreadFiber {A : Finset G} {y m x : G} {k i : ℕ} :
    (x,i) ∈ spreadFiber A y k m ↔ (x ∈ bad A y k ∧ i < k) ∧ x+i•y=m := by
  unfold spreadFiber
  rw [Finset.mem_filter,spreadPairs,Finset.mem_product,Finset.mem_range]
  rfl

theorem spread_count_generic (A : Finset G) (y : G) (k N : ℕ) (U : Finset G)
    (hU : ∀ x ∈ bad A y k, ∀ i : ℕ, i < k → x+i•y ∈ U)
    (hN : ∀ m ∈ U, (spreadFiber A y k m).card ≤ N) :
    k*(bad A y k).card ≤ N*U.card := by
  have hm : Set.MapsTo (spreadMap y) ↑(spreadPairs A y k) ↑U := by
    rintro ⟨x,i⟩ hp
    have h : x ∈ bad A y k ∧ i < k := by
      simpa [spreadPairs] using hp
    exact hU x h.1 i h.2
  have he := Finset.card_eq_sum_card_fiberwise hm
  change (spreadPairs A y k).card = ∑ m ∈ U, (spreadFiber A y k m).card at he
  rw [spreadPairs,Finset.card_product,Finset.card_range,mul_comm] at he
  rw [he]
  exact (Finset.sum_le_sum hN).trans_eq (by rw [Finset.sum_const]; simp [Nat.mul_comm])

theorem fiber_index_bound (A : Finset G) (y m : G) (k : ℕ) :
    (spreadFiber A y k m).card ≤
      ((Finset.range k).filter fun i => m-i•y ∈ A ∧ (m-i•y)+y ∉ A).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · rintro ⟨x,i⟩ hp
    have h := mem_spreadFiber.mp hp
    have he : m-i•y=x := by rw [← h.2]; abel
    have hx := (mem_bad.mp h.1.1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1.2,he ▸ hx⟩
  · rintro ⟨x,i⟩ hp ⟨x',j⟩ hp' he
    change i=j at he
    subst j
    have h := (mem_spreadFiber.mp hp).2.trans (mem_spreadFiber.mp hp').2.symm
    exact Prod.ext (add_left_injective _ h) rfl

theorem spread_count (A : Finset G) (y : G) (k N : ℕ) (U : Finset G)
    (hU : ∀ x ∈ bad A y k, ∀ i : ℕ, i < k → x+i•y ∈ U)
    (hN : ∀ m : G, ((Finset.range k).filter fun i =>
      m-i•y ∈ A ∧ (m-i•y)+y ∉ A).card ≤ N) :
    k*(bad A y k).card ≤ N*U.card :=
  spread_count_generic A y k N U hU (fun m _ => (fiber_index_bound A y m k).trans (hN m))

theorem fiber_start_bound (A : Finset G) (y m : G) (k : ℕ)
    (hinj : Function.Injective (fun i : ℕ => i•y)) :
    (spreadFiber A y k m).card ≤
      ((bad A y k).filter fun x => ∃ j : ℕ, j < k ∧ x+j•y=m).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨x,i⟩ hp
    have h := mem_spreadFiber.mp hp
    exact Finset.mem_filter.mpr ⟨h.1.1,⟨i,h.1.2,h.2⟩⟩
  · rintro ⟨x,i⟩ hp ⟨x',j⟩ hp' he
    change x=x' at he
    subst x'
    have h := (mem_spreadFiber.mp hp).2.trans (mem_spreadFiber.mp hp').2.symm
    exact Prod.ext rfl (hinj (add_right_injective _ h))

theorem spread_count_starts (A : Finset G) (y : G) (k N : ℕ)
    (hinj : Function.Injective (fun i : ℕ => i•y))
    (hN : ∀ m : G, ((bad A y k).filter fun x =>
      ∃ j : ℕ, j < k ∧ x+j•y=m).card ≤ N) :
    k*(bad A y k).card ≤ N*(spread A y k).card :=
  spread_count_generic A y k N (spread A y k)
    (fun x hx i hi => mem_spread.mpr ⟨x,hx,i,hi,rfl⟩)
    (fun m _ => (fiber_start_bound A y m k hinj).trans (hN m))

end Lattice.PatternExits
