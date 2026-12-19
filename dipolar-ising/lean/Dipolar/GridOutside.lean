module

public import Dipolar.FaceLabel

/-!
# The unbounded face and the filled body

Escape is defined by reaching arbitrarily far to the right. A free
row gives immediate escape. A free column reaches a free row. The
filled body therefore lies in the product of the two projections of
the support, even when the support is disconnected.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.FaceLabel
open scoped Classical

namespace Dipolar.GridOutside

def beyond (S : Finset Site) (x : Site) :=
  ∀ R : ℤ, ∃ y, around S x y ∧ R < y.1

def rectangle (S : Finset Site) := S.image Prod.fst ×ˢ S.image Prod.snd
def fill (S : Finset Site) := (rectangle S).filter (fun i => ¬beyond S i)

variable {S T : Finset Site} {a b : Site}

theorem high (S : Finset Site) : ∃ R : ℤ, ∀ x ∈ S, x.1 < R ∧ x.2 < R := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨R,p⟩ := ih
    refine ⟨max R (max a.1 a.2 + 1),fun x h => ?_⟩
    rcases mem_insert.mp h with rfl|u
    · omega
    · have z := p x u
      omega

theorem free (t : beyond S a) : a ∉ S := by
  obtain ⟨_,l,_⟩ := t 0
  exact l.left

theorem follow (p : around S a b) (e : beyond S b) : beyond S a := by
  intro R
  obtain ⟨y,q,h⟩ := e R
  exact ⟨y,p.join q,h⟩

theorem row (h : ∀ i : ℤ, a.1 ≤ i → (i,a.2) ∉ S) : beyond S a := by
  intro R
  let x := max a.1 (R+1)
  have p : a.1 ≤ x := le_max_left ..
  exact ⟨(x,a.2),Link.horizontal _ _ _ (fun i l _ => h i (by omega)),
    lt_max_of_lt_right (by omega)⟩

theorem column (h : ∀ i : ℤ, a.2 ≤ i → (a.1,i) ∉ S) : beyond S a := by
  obtain ⟨R,p⟩ := high S
  let y := max a.2 R
  have l : a.2 ≤ y := le_max_left ..
  have k : R ≤ y := le_max_right ..
  have u : around S a (a.1,y) := Link.vertical _ _ _ (fun i z _ => h i (by omega))
  exact follow u (row (fun i _ t => (p _ t).2.not_ge k))

theorem unique (u : beyond S a) (v : beyond S b) : around S a b := by
  obtain ⟨R,p⟩ := high S
  have pathTo (x : Site) (e : beyond S x) : around S x (R,R) := by
    obtain ⟨y,q,d⟩ := e R
    have l : around S y (y.1,R) :=
      Link.vertical _ _ _ (fun _ _ _ t => (p _ t).1.not_ge d.le)
    have g : around S (y.1,R) (R,R) :=
      Link.horizontal _ _ _ (fun _ _ _ t => (lt_irrefl R (p _ t).2))
    exact (q.join l).join g
  exact (pathTo a u).join (pathTo b v).back

theorem exists_out (S : Finset Site) : ∃ a, beyond S a := by
  obtain ⟨R,p⟩ := high S
  exact ⟨(R,R),row (fun _ _ h => (lt_irrefl R (p _ h).2))⟩

theorem inside (e : ¬beyond S a) : a ∈ rectangle S := by
  rw [rectangle,mem_product]
  constructor
  · by_contra h
    exact e (column fun i _ t => h (mem_image.mpr ⟨_,t,rfl⟩))
  · by_contra h
    exact e (row fun i _ t => h (mem_image.mpr ⟨_,t,rfl⟩))

theorem mem : a ∈ fill S ↔ ¬beyond S a :=
  ⟨fun u => (mem_filter.mp u).2,fun e => mem_filter.mpr ⟨inside e,e⟩⟩

theorem outside : a ∉ fill S ↔ beyond S a := by rw [mem,not_not]

theorem contains (S : Finset Site) : S ⊆ fill S :=
  fun _ h => mem.mpr (fun e => free e h)

theorem area (S : Finset Site) : (fill S).card ≤ S.card ^ 2 := by
  refine (card_le_card (filter_subset ..)).trans ?_
  rw [rectangle,card_product,pow_two]
  exact Nat.mul_le_mul card_image_le card_image_le

theorem leaves (e : a ∈ fill S) (d : b ∉ fill S) (v : close a b) : a ∈ S := by
  by_contra t
  have g := outside.mp d
  exact mem.mp e (follow ((Link.here t).next v (free g)) g)

theorem raised (e : a ∈ fill S) (d : a ∉ S) : ∃ b ∈ S, a.1 < b.1 := by
  by_contra! h
  refine mem.mp e (row (fun i l u => ?_))
  have z : i ≤ a.1 := h _ u
  rw [le_antisymm z l] at u
  exact d u

end Dipolar.GridOutside
