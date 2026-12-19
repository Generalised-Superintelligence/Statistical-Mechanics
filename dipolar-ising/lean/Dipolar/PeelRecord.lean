module

public import Dipolar.BareShape
public import Dipolar.ErasureCost

/-!
# Iterated finite comparison for a whole shape

At fixed record, project out one hole. For a fixed projected tile
the states of the removed hole inject into the previous table.
Independence of distinct hole fillings is unnecessary. Each may
have a source determined by all other fillings.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPath Dipolar.GridOutside Dipolar.GridHoles
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed Dipolar.OuterTile
open Dipolar.ShapeRecord Dipolar.HoleCut Dipolar.BareShape Dipolar.ErasureCost
open Thermal Thermal.ShapeSum Thermal.Cavity
open scoped Classical

namespace Dipolar.PeelRecord

variable {A Λ Ω : Type} {M : CellLabels.System A Λ} {q : Λ} {Q H : Finset Site} {n : ℕ}

def remove (H : Finset Site) (r : Λ) (g : Tile M q Q n) :=
  if p : Piece g H r then cut p else g

def fillIn (H : Finset Site) (r : Λ) (g : Tile M q Q n) :=
  crop M g.x r (room g.S H)

def slot (S : Finset Site) (l : Finset Site → Λ) (H : Finset Site) : Hole Λ :=
  ⟨l H,room S H⟩

variable {g k : Tile M q Q n} {l : Finset Site → Λ} {r : Λ}
variable (R : Hole Λ → Table Ω → Prop) (z : Tile M q Q n → ℝ)
variable (read : (Site → A) → Ω)

def price (g : Tile M q Q n) (H : Finset Site) (r : Λ) :=
  ∀ k : Tile M q Q n, record k = record g →
    ∃ T, R ⟨r,room g.S H⟩ T ∧
      ∀ y : Tile M q Q n, record y = record g → remove H r y = k →
        read (fillIn H r y) ∈ T.states ∧
        z y ≤ z k + T.score (read (fillIn H r y))

def inject (M : CellLabels.System A Λ) (read : (Site → A) → Ω) :=
  ∀ x y, legal M x → legal M y → read x = read y → x = y

variable {R z read}

theorem fiber (p : Piece g H r) (e : record k = record g) :
    remove H r k = cut (transfer p e.symm) := by
  have w := transfer p e.symm
  simp only [remove,w,↓reduceDIte]

theorem retains (p : Piece g H r) (e : record k = record g) :
    record (remove H r k) = record g := by
  rw [fiber p e,shape,e]

theorem pair (p : Piece g H r) (d : inject M read)
    {a b : Tile M q Q n} (u : record a = record g) (v : record b = record g)
    (w : remove H r a = remove H r b) (f : read (fillIn H r a) = read (fillIn H r b)) : a = b := by
  rw [fiber p u,fiber p v] at w
  have legalFill (x : Tile M q Q n) (m : record x = record g) : legal M (fillIn H r x) :=
    compatible x.valid.1 (unchanged (transfer p m.symm))
  have e := d _ _ (legalFill a u) (legalFill b v) f
  have h := u.trans v.symm
  unfold fillIn at e
  rw [← same h] at e
  exact BareShape.split _ _ h w e

def left (g : Tile M q Q n) (l : List (Finset Site)) (B : Finset (Tile M q Q n)) :=
  ∀ y ∈ B, record y = record g ∧ ∀ i ∈ bad y, i ∉ g.S → ∃ H ∈ l, i ∈ room g.S H

theorem advance (p : Piece g H r) {B : Finset (Tile M q Q n)} {L : List (Finset Site)}
    (a : left g (H::L) B) : left g L (B.image (remove H r)) := by
  intro k b
  obtain ⟨y,u,rfl⟩ := mem_image.mp b
  obtain ⟨e,t⟩ := a y u
  refine ⟨retains p e,fun i h v => ?_⟩
  rw [fiber p e,lost,same e] at h
  obtain ⟨x,d⟩ := mem_sdiff.mp h
  obtain ⟨J,k,w⟩ := t i x v
  rcases List.mem_cons.mp k with rfl|k
  · exact (d w).elim
  exact ⟨J,k,w⟩

theorem integrate (d : inject M read) (a : bare g) (L : List (Finset Site))
    (p : ∀ H ∈ L, Piece g H (l H)) (v : ∀ H ∈ L, price R z read g H (l H))
    {B : Finset (Tile M q Q n)} (b : left g L B) :
    peel R z g (L.map (slot g.S l)) B := by
  induction L generalizing B with
  | nil =>
    rw [List.map_nil,peel]
    intro k e
    obtain ⟨h,u⟩ := b k e
    apply mem_singleton.mpr
    apply BareShape.unique h _ a
    apply Subset.antisymm _ (GridParts.component.mp (shell k)).2.2.1
    intro i y
    rw [same h]
    by_contra j
    obtain ⟨J,q,_⟩ := u i y j
    cases q
  | cons H L ih =>
    have j := p H List.mem_cons_self
    rw [List.map_cons,peel]
    refine ⟨remove H (l H),?_,ih (fun U h => p U (List.mem_cons_of_mem _ h))
      (fun U h => v U (List.mem_cons_of_mem _ h)) (advance j b)⟩
    intro k e
    have r : record k = record g := by
      obtain ⟨y,c,rfl⟩ := mem_image.mp e
      exact retains j (b y c).1
    obtain ⟨U,s,t⟩ := v H List.mem_cons_self k r
    refine ⟨U,s,fun y => read (fillIn H (l H) y),?_,?_,?_⟩
    · intro y h w i u
      obtain ⟨x,c⟩ := mem_filter.mp h
      obtain ⟨m,o⟩ := mem_filter.mp i
      exact pair j d (b y x).1 (b w m).1 (c.trans o.symm) u
    · intro y h
      obtain ⟨x,c⟩ := mem_filter.mp h
      exact (t y (b y x).1 c).1
    · intro y h
      obtain ⟨x,c⟩ := mem_filter.mp h
      exact (t y (b y x).1 c).2

def holesAt (g : Tile M q Q n) (l : Finset Site → Λ) :=
  (holes g.S).toList.map (slot g.S l)

theorem plan (g : Tile M q Q n) (l : Finset Site → Λ) :
    Plan (box g) (holesAt g l) (g.S.card:ℝ) 40 := by
  constructor
  · exact_mod_cast card_pos.mpr (live g)
  · simp only [holesAt,List.map_map,sum_map_toList,Function.comp_def,slot,
      ErasureCost.area,OuterTile.box]
    exact_mod_cast total_area g.S
  · simp only [holesAt,List.map_map,sum_map_toList,Function.comp_def,slot,edge,OuterTile.box]
    exact_mod_cast total_perimeter g.S

theorem labels (g : Tile M q Q n) :
    ∃ l : Finset Site → Λ, ∀ H ∈ holes g.S, Piece g H (l H) := by
  let _ : Nonempty Λ := ⟨q⟩
  choose! L t using fun H h => piece g (H := H) h
  exact ⟨L,t⟩

variable [Fintype A]

theorem start (g : Tile M q Q n) :
    left g (holes g.S).toList (group record (record g)) := by
  intro k h
  have w : record k = record g := (mem_filter.mp h).2
  refine ⟨w,?_⟩
  rw [← same w]
  intro i u v
  obtain ⟨H,a,e⟩ := account k u v
  exact ⟨H,mem_toList.mpr a,e⟩

theorem projection (d : inject M read) (a : bare g) (u : ∀ H ∈ holes g.S, Piece g H (l H))
    (p : ∀ H ∈ holes g.S, price R z read g H (l H)) :
    peel R z g (holesAt g l) (group record (record g)) :=
  integrate d a _ (fun _ h => u _ (mem_toList.mp h))
    (fun _ h => p _ (mem_toList.mp h)) (start g)

end Dipolar.PeelRecord
