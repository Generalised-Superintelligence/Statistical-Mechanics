module

public import Dipolar.SingleBody

/-!
# A single body and its interior configurations

All other supports of a single body are strictly nested in its
outer support. Cutting out a hole changes only the exterior
condition. The residual configuration fits in the reduced domain
and automatically obeys the previous area cutoff.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.GridOutside
open Dipolar.HullNesting Dipolar.GridParts Dipolar.GridHoles Dipolar.FaceLabel
open Dipolar.CellLabels Dipolar.SingleBody
open scoped Classical

namespace Dipolar.Enclosed

variable {A Λ : Type*} (M : CellLabels.System A Λ)

def fits (D U : Finset Site) (n : ℕ) :=
  ∀ S ∈ parts D, fill S ⊆ U ∧ (fill S).card ≤ n

def allowed (q : Λ) (U : Finset Site) (n : ℕ) (x : Site → A) :=
  legal M x ∧ base M x q U ∧ ∃ D, support M x D ∧ fits D U n

variable {M} {q : Λ} {x : Site → A} {D S T U H : Finset Site} {n : ℕ}

theorem under (s : S ∈ parts D) (e : D ⊆ fill S) (t : T ∈ parts D) (v : T ≠ S) :
    ∃ H ∈ holes S, fill T ⊆ room S H := by
  have a := component.mp s
  have b := component.mp t
  have z := nested b.1 b.2.1 a.2.1 (separated t s v) (b.2.2.1.trans e)
  obtain ⟨i,h⟩ := b.1
  exact project ⟨i,contains T h⟩ (joined b.1 b.2.1) z.1 z.2

theorem is_top (s : S ∈ parts D) (e : D ⊆ fill S) : S ∈ tops D := by
  refine top.mpr ⟨s,fun T t h => ?_⟩
  by_contra v
  obtain ⟨H,g,k⟩ := under s e t v
  exact (room_size (component.mp s).1 g).not_ge (card_le_card (h.trans k))

theorem maximal (s : S ∈ parts D) (e : D ⊆ fill S) : fits D (fill S) (fill S).card := by
  intro T t
  have k : fill T ⊆ fill S := by
    by_cases h : T = S
    · subst T; exact Subset.refl _
    obtain ⟨H,g,f⟩ := under s e t h
    exact fun _ y => (inner g (mem_sdiff.mp (f y)).1).1
  exact ⟨k,card_le_card k⟩

theorem only (s : S ∈ parts D) (e : D ⊆ fill S) (t : T ∈ tops D) : T = S :=
  ((top.mp t).2 _ s (maximal s e _ (top.mp t).1).1).symm

theorem room_exact (s : S ∈ parts D) (g : H ∈ holes S) :
    D ∩ H = D ∩ room S H := by
  ext i
  rw [mem_inter,mem_inter,room,mem_sdiff]
  exact ⟨fun z => ⟨z.1,z.2,fun u => bank_ok s ⟨(inner g z.2).2,near.mp u⟩ z.1⟩,
    fun z => ⟨z.1,z.2.1⟩⟩

theorem cut_part (s : S ∈ parts D) (g : H ∈ holes S) (t : T ∈ parts (D ∩ H)) :
    T ∈ parts D := by
  obtain ⟨a,b,c,e⟩ := component.mp t
  refine component.mpr ⟨a,b,c.trans inter_subset_left,fun i p j f h => ?_⟩
  have u := (mem_inter.mp (c p)).2
  by_cases v : j ∈ H
  · exact e _ p _ (mem_inter.mpr ⟨f,v⟩) h
  have k := GridHoles.side g u v h
  exact False.elim ((inner g u).2 ((component.mp s).2.2.2 _ k i (mem_inter.mp (c p)).1 (swap h)))

theorem reduced (s : S ∈ parts D) (e : D ⊆ fill S) (g : H ∈ holes S)
    (k : (fill S).card ≤ n+1) : fits (D ∩ H) (room S H) n := by
  intro T t
  obtain ⟨i,d⟩ := (component.mp t).1
  have u := (mem_inter.mp ((component.mp t).2.2.1 d)).2
  have v : T ≠ S := fun j => (inner g u).2 (j ▸ d)
  obtain ⟨J,h,l⟩ := under s e (cut_part s g t) v
  have y := (mem_sdiff.mp (l (contains T d))).1
  have j : J = H := GridParts.unique h g y u
  subst J
  exact ⟨l,by have a := card_le_card l; have b := room_size (component.mp s).1 g; omega⟩

def consistent (S : Finset Site) (x : Site → A) (r : Λ) (H : Finset Site) :=
  ∀ i ∈ H, i ∈ fence S → x i = M.pure r i

theorem assignment (l : legal M x) (p : support M x D) (s : S ∈ parts D)
    (q : Λ) (g : H ∈ holes S) : ∃ r : Λ, consistent (M := M) S x r H := by
  obtain ⟨i,u,b⟩ := touches (component.mp s).1 g
  refine ⟨label M x q i,fun j y z => ?_⟩
  have a : bank S j := ⟨(inner g y).2,near.mp z⟩
  have v := FaceLabel.unique (direction l p s q) (component.mp s).2.1 b a (across g u y)
  rw [v]
  exact realize p (bank_ok s a)

theorem bank_room (g : H ∈ holes S) {i : Site} (v : bank (room S H) i) :
    i ∈ H ∧ i ∈ fence S := by
  obtain ⟨p,j,t,k⟩ := v
  have u : i ∈ H := by
    by_contra b
    have e := GridHoles.side g (mem_sdiff.mp t).1 b k
    exact (mem_sdiff.mp t).2 (near.mpr ⟨i,e,swap k⟩)
  exact ⟨u,Classical.byContradiction fun d => p (mem_sdiff.mpr ⟨u,d⟩)⟩

theorem hole (l : legal M x) (p : support M x D) (s : S ∈ parts D) (e : D ⊆ fill S)
    (g : H ∈ holes S) (k : (fill S).card ≤ n+1)
    (w : consistent (M := M) S x q H) :
    allowed M q (room S H) n (crop M x q (room S H)) := by
  have c : outsideLabel M x q (room S H) :=
    fun i v => w i (bank_room g v).1 (bank_room g v).2
  refine ⟨compatible l c,off_body M x q _,_,retained p _ _,?_⟩
  rw [← room_exact s g]
  exact reduced s e g k

theorem collar (w : consistent (M := M) S x q H) {i : Site} (p : i ∈ H) :
    crop M x q (room S H) i = x i := by
  by_cases h : i ∈ fence S
  · exact (off_body M x q _ _ (fun v => (mem_sdiff.mp v).2 h)).trans (w _ p h).symm
  · exact on_body M x q (mem_sdiff.mpr ⟨p,h⟩)

end Dipolar.Enclosed
