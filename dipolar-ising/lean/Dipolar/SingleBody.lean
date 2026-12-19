module

public import Dipolar.CellLabels

/-!
# Restricting a configuration to one outer contour

Only cells adjacent to a cut need inspection. Each has the exterior
label on the outside. The operation keeps every defect in the body,
including those of all nested contours.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath
open Dipolar.GridOutside Dipolar.HullNesting Dipolar.GridParts Dipolar.FaceLabel
open Dipolar.CellLabels
open scoped Classical

namespace Dipolar.SingleBody

variable {A Λ : Type*} (M : CellLabels.System A Λ)

def crop (x : Site → A) (q : Λ) (U : Finset Site) (i : Site) :=
  if i ∈ U then x i else M.pure q i

def outsideLabel (x : Site → A) (q : Λ) (U : Finset Site) :=
  ∀ i, bank U i → x i = M.pure q i

def body (x : Site → A) (q : Λ) (S : Finset Site) :=
  legal M x ∧ base M x q (fill S) ∧ ∃ D, support M x D ∧ S ∈ parts D

variable {M} {q : Λ} {x y : Site → A} {D S U V : Finset Site} {i j : Site}

theorem exact_support (u : support M x D) (v : support M x S) : D = S := by
  ext i; rw [u i,v i]

theorem contained (p : support M x D) (e : base M x q U) : D ⊆ U := by
  intro i v
  by_contra h
  exact (p i).mp v ⟨q,e i h⟩

theorem full (e : base M x q U) :
    support M x (U.filter fun i => ¬regular M x i) := by
  intro i
  rw [mem_filter]
  exact and_iff_right_of_imp (fun a => Classical.byContradiction fun v => a ⟨q,e i v⟩)

theorem restrict (h : S ⊆ U) (s : S ∈ parts D) : S ∈ parts (D ∩ U) := by
  obtain ⟨n,c,k,e⟩ := component.mp s
  exact component.mpr ⟨n,c,fun _ i => mem_inter.mpr ⟨k i,h i⟩,
    fun _ i _ j v => e _ i _ (mem_inter.mp j).1 v⟩

theorem on_body (M : CellLabels.System A Λ) (x : Site → A) (q : Λ) (a : i ∈ U) :
    crop M x q U i = x i := by simp [crop,a]

theorem off_body (M : CellLabels.System A Λ) (x : Site → A) (q : Λ) (U : Finset Site) :
    base M (crop M x q U) q U := fun _ a => by simp [crop,a]

theorem along (b : outsideLabel M x q U) (a : i ∈ U) (v : close i j) :
    crop M x q U j = x j := by
  by_cases k : j ∈ U
  · exact on_body M x q k
  exact (off_body M x q U j k).trans (b j ⟨k,i,a,v⟩).symm

theorem compatible (h : legal M x) (b : outsideLabel M x q U) : legal M (crop M x q U) := by
  intro i j v
  by_cases a : i ∈ U
  · rw [on_body _ _ _ a,along b a v]
    exact h _ _ v
  by_cases c : j ∈ U
  · rw [along b c (swap v),on_body _ _ _ c]
    exact h _ _ v
  simp only [crop,a,c,↓reduceIte]
  exact M.legal q i j v

theorem retained (p : support M x D) (q : Λ) (U : Finset Site) :
    support M (crop M x q U) (D ∩ U) := by
  intro i
  by_cases a : i ∈ U
  · rw [mem_inter,p i]
    simp [regular,crop,a]
  · have e : regular M (crop M x q U) i := ⟨q,off_body M x q U i a⟩
    simp [a,e]

theorem take (h : legal M x) (p : support M x D) (e : base M x q U) (s : S ∈ tops D) :
    body M (crop M x q (fill S)) q S := by
  have b : outsideLabel M x q (fill S) :=
    fun _ a => exterior h p e (GridExterior.away s a)
  exact ⟨compatible h b,off_body M x q (fill S),_,retained p _ _,restrict (contains _) (top.mp s).1⟩

theorem label_out (h : legal M x) (p : support M x D) (e : base M x q U)
    (s : S ∈ tops D) {r : Site → Λ} (t : traces S (label M x q) r) (a : i ∉ fill S) :
    r i = q := by
  obtain ⟨k,g⟩ := GridExterior.fill_bank (GridExterior.top D |>.live _ s)
  obtain ⟨j,u,v⟩ := g.2
  have y : bank S k := ⟨fun z => g.1 (contains S z),j,leaves u g.1 v,v⟩
  have m := t.2 i k (GridOutside.unique (outside.mp a) (outside.mp g.1))
  exact m.trans ((t.1 k y).trans (identify q (exterior h p e (GridExterior.away s g))))

theorem alone (h : legal M x) (p : support M x D) (e : base M x q U)
    (s : S ∈ tops D) {r : Site → Λ} (t : traces S (label M x q) r) :
    base M (isolate M x S r) q (fill S) := by
  intro i a
  have b : i ∉ S := fun u => a (contains S u)
  simp [isolate,b,label_out h p e s t a]

end Dipolar.SingleBody
