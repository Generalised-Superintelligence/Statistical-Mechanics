module

public import Dipolar.SupportCount

/-!
# Agreement outside all outermost bodies

A locally constant label off a separated collection of filled bodies
has a unique value there. Extend the label across one body at a time.
This avoids any planarity convention at a diagonal contact.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath Dipolar.FaceLabel
open Dipolar.GridOutside Dipolar.HullNesting Dipolar.GridParts

namespace Dipolar.GridExterior

def clearOf (A : Finset (Finset Site)) (i : Site) := ∀ S ∈ A, i ∉ fill S

def flat {Λ : Type*} (A : Finset (Finset Site)) (l : Site → Λ) :=
  ∀ i j, clearOf A i → clearOf A j → close i j → l i = l j

structure Packing (A : Finset (Finset Site)) : Prop where
  live : ∀ S ∈ A, S.Nonempty
  link : ∀ S ∈ A, connected S
  gap : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → apart (fill S) (fill T)

variable {A : Finset (Finset Site)} {S T D : Finset Site} {a b : Site}

theorem top (D : Finset Site) : Packing (tops D) :=
  ⟨fun _ s => (component.mp (GridParts.top.mp s).1).1,
    fun _ s => (component.mp (GridParts.top.mp s).1).2.1,
    fun _ s _ t => isolated s t⟩

theorem exposed (h : clearOf (tops D) a) : a ∉ D := by
  intro v
  obtain ⟨S,s,p⟩ := shelter v
  exact h S s p

theorem away (s : S ∈ tops D) (x : bank (fill S) a) : clearOf (tops D) a := by
  intro T t k
  by_cases u : T = S
  · exact x.1 (u ▸ k)
  obtain ⟨_,b,d,e⟩ := x
  exact isolated s t (Ne.symm u) _ d _ k e

theorem along (x : a ∉ fill S) (y : b ∉ fill S) : around (fill S) a b := by
  have g := GridOutside.unique (outside.mp x) (outside.mp y)
  clear y
  induction g with
  | here _ => exact .here x
  | next p h k ih =>
    exact Link.next ih h (outside.mpr (follow (Link.next p h k).back (outside.mp x)))

theorem fill_bank (s : S.Nonempty) : ∃ i, bank (fill S) i := by
  obtain ⟨x,y⟩ := exists_out S
  obtain ⟨a,u⟩ := s
  obtain ⟨i,_,p⟩ := entrance ⟨a,contains S u⟩ (outside.mpr y)
  exact ⟨i,p⟩

theorem step (x : a ∉ fill S) (k : clearOf A a) : clearOf (insert S A) a := by
  intro T t
  rcases mem_insert.mp t with rfl|u
  · exact x
  · exact k T u

variable {Λ : Type*} {l : Site → Λ}

theorem constant (h : Packing A) (p : flat A l) (u : clearOf A a) (v : clearOf A b) :
    l a = l b := by
  induction A using Finset.induction_on generalizing l with
  | empty =>
    have f (i) : clearOf ∅ i := by simp [clearOf]
    exact Link.const (everywhere a b) (fun i j _ _ => p i j (f _) (f _))
  | @insert S A n ih =>
    have s := mem_insert_self S A
    have add (T) (t : T ∈ A) : T ∈ insert S A := mem_insert_of_mem t
    have k : Packing A := ⟨fun _ t => h.live _ (add _ t),fun _ t => h.link _ (add _ t),
      fun _ t _ r => h.gap _ (add _ t) _ (add _ r)⟩
    have m (i : Site) (e : bank (fill S) i) : clearOf (insert S A) i := by
      refine step e.1 (fun T t z => ?_)
      obtain ⟨_,j,b,g⟩ := e
      exact h.gap _ s _ (add T t) (by rintro rfl; contradiction) _ b _ z g
    have c : coherent (fill S) l := fun i j x y => p i j (m _ x) (m _ y)
    obtain ⟨i,y⟩ := fill_bank (h.live S s)
    have f (j) (e : bank (fill S) j) : l i = l j :=
      FaceLabel.unique c (joined (h.live _ s) (h.link _ s)) y e (along y.1 e.1)
    let r (j) := if j ∈ fill S then l i else l j
    have d : flat A r := by
      intro x y e g t
      by_cases b : x ∈ fill S <;> by_cases w : y ∈ fill S <;> simp only [r,b,w,↓reduceIte]
      · exact f y ⟨w,x,b,t⟩
      · exact (f x ⟨b,y,w,swap t⟩).symm
      · exact p _ _ (step b e) (step w g) t
    have z := ih k d (fun _ e => u _ (add _ e)) (fun _ e => v _ (add _ e))
    simpa only [r,u _ s,v _ s,↓reduceIte] using z

theorem complement (h : ∀ i j, i ∉ D → j ∉ D → close i j → l i = l j)
    (u : clearOf (tops D) a) (v : clearOf (tops D) b) : l a = l b :=
  constant (top D) (fun i j x y => h i j (exposed x) (exposed y)) u v

end Dipolar.GridExterior
