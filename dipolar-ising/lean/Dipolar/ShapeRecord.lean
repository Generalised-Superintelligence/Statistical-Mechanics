module

public import Dipolar.TileMap
public import Thermal.FillingCode

/-!
# What an unfilled shape records

The cells of the support and its one-cell neighborhood determine
the exterior and all hole labels. The number of such records grows
at most exponentially in support size, even when the enclosed area
is quadratic in that size.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPath Dipolar.GridOutside
open Dipolar.GridHoles Dipolar.CellLabels Dipolar.SingleBody Dipolar.OuterTile
open Thermal Thermal.ShapeSum Thermal.FillingCode
open scoped Classical

namespace Dipolar.ShapeRecord

variable {A Λ : Type} {M : CellLabels.System A Λ} {q : Λ} {Q : Finset Site} {n : ℕ}

abbrev Shape (A : Type) := Finset Site × (Site → A)

def record (g : Tile M q Q n) : Shape A := (g.S,crop M g.x q (fence g.S))
def index (a : Shape A) := a.1.card - 1

variable {g k : Tile M q Q n}

theorem length (g : Tile M q Q n) : index (record g) + 1 = g.S.card :=
  Nat.sub_add_cancel (card_pos.mpr (live g))

theorem same (p : record g = record k) : g.S = k.S := congrArg Prod.fst p

theorem same_on (p : record g = record k) (i : Site) (e : i ∈ fence g.S) : g.x i = k.x i := by
  have h : crop M g.x q (fence g.S) i = crop M k.x q (fence k.S) i := congrFun (congrArg Prod.snd p) i
  rw [← same p,on_body _ _ _ e,on_body _ _ _ e] at h
  exact h

theorem frozen (p : record g = record k) {H : Finset Site} {r : Λ}
    (h : Enclosed.consistent (M := M) g.S g.x r H) :
    Enclosed.consistent (M := M) g.S k.x r H :=
  fun i t d => (same_on p i d).symm.trans (h _ t d)

def faithful (M : CellLabels.System A Λ) (read : Site → A → Bool) :=
  ∀ x y, legal M x → legal M y → (∀ i, read i (x i) = read i (y i)) → x = y

variable [Fintype A]

theorem count (s : Finset (Shape A)) (u : ∀ a ∈ s, ∃ g : Tile M q Q n, record g = a)
    (S : Finset Site) :
    (s.filter fun a => a.1 = S).card ≤ Fintype.card A ^ (fence S).card := by
  have inj : Set.InjOn (fun a : Shape A => fun i : ↥(fence S) => a.2 i)
      ↑(s.filter fun a => a.1 = S) := by
    intro a h b k v
    obtain ⟨g,rfl⟩ := u _ (mem_filter.mp h).1
    obtain ⟨r,rfl⟩ := u _ (mem_filter.mp k).1
    have x : g.S = S := (mem_filter.mp h).2
    have y : r.S = S := (mem_filter.mp k).2
    apply Prod.ext (x.trans y.symm)
    ext i
    by_cases e : i ∈ fence S
    · exact congrFun v ⟨i,e⟩
    simp only [record,x,y,crop,e,↓reduceIte]
  have a := card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_fun,Fintype.card_coe] at a
  exact a

theorem fillings {read : Site → A → Bool} (f : faithful M read) (a : Shape A) :
    (group (record (M := M) (q := q) (Q := Q) (n := n)) a).card ≤
      2 ^ (fill a.1).card := by
  let S := group (record (M := M) (q := q) (Q := Q) (n := n)) a
  have e (g : Tile M q Q n) (k : g ∈ S) : g.S = a.1 :=
    congrArg Prod.fst (mem_filter.mp k).2
  have inj : Set.InjOn (fun g : Tile M q Q n => fun i : ↥(fill a.1) => read i (g.x i)) ↑S := by
    intro g h k t d
    apply OuterTile.identify
    apply f _ _ g.valid.1 k.valid.1
    intro i
    by_cases v : i ∈ fill a.1
    · exact congrFun d ⟨i,v⟩
    rw [g.valid.2.1 i (by rw [e g h]; exact v),k.valid.2.1 i (by rw [e k t]; exact v)]
  have d := card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool] at d
  exact d

def rate (A : Type) [Fintype A] : ℝ := ((405 * (Fintype.card A)^9:ℕ):ℝ)

omit [Fintype A] in
theorem square (a : Shape A) : (fill a.1).card ≤ side (index a) :=
  (GridOutside.area a.1).trans (Nat.pow_le_pow_left (by unfold index; omega) 2)

theorem layout {read : Site → A → Bool} (f : faithful M read)
    (cost : Tile M q Q n → ℝ) (J : Tile M q Q n → Tile M q Q n → ℝ)
    (sym : ∀ g h, J g h = J h g) (diag : ∀ g, J g g = 0) :
    Layout (gas M q Q n cost J sym diag) record index (rate A) := by
  let G := gas M q Q n cost J sym diag
  have positive : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨M.pure q 0⟩
  refine ⟨by unfold rate; positivity,?_,fun g => square (record g),?_,?_⟩
  · intro i j
    let E := ((hit G i).image record).filter (fun l => index l = j)
    have v (a) (x : a ∈ E) : ∃ g : Tile M q Q n, record g = a := by
      obtain ⟨g,_,e⟩ := mem_image.mp (mem_filter.mp x).1
      exact ⟨g,e⟩
    have h (a) (x : a ∈ E) : connected a.1 ∧ i ∈ fill a.1 ∧ a.1.card = j+1 := by
      obtain ⟨y,b⟩ := mem_filter.mp x
      obtain ⟨g,c,rfl⟩ := mem_image.mp y
      exact ⟨joins g,(mem_filter.mp c).2,(length g).symm.trans (congrArg (·+1) b)⟩
    have d (S : Finset Site) : (E.filter fun a => a.1 = S).card ≤
        ((Fintype.card A)^9)^(j+1) := by
      by_cases t : (E.filter fun a => a.1 = S).Nonempty
      · obtain ⟨a,z⟩ := t
        obtain ⟨w,rfl⟩ := mem_filter.mp z
        rw [← pow_mul,← (h a w).2.2]
        exact (count E v a.1).trans (Nat.pow_le_pow_right positive (size _))
      · rw [not_nonempty_iff_eq_empty.mp t,card_empty]; exact Nat.zero_le _
    unfold rate
    exact_mod_cast SupportCount.count Prod.fst i (j+1) _ E h d
  · intro g
    exact (size (box g)).trans (Nat.mul_le_mul_left _ (square (record g)))
  · intro a
    exact (fillings f a).trans (Nat.pow_le_pow_right (by decide) (square a))

end Dipolar.ShapeRecord
