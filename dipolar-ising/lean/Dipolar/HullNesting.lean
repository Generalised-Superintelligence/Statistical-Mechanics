module

public import Dipolar.GridOutside

/-!
# The dichotomy for two separated supports

A connected set avoiding the support cannot change sides of its
filled boundary. If two supports each lay inside the other, each
would have a strictly larger rightmost coordinate than the other.
This gives nesting with a one-cell gap, or separation of the bodies.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath
open Dipolar.FaceLabel Dipolar.GridOutside

namespace Dipolar.HullNesting

def apart (S T : Finset Site) := ∀ a ∈ S, ∀ b ∈ T, ¬close a b

variable {S T U : Finset Site} {a b : Site}

theorem apart.symm (h : apart S T) : apart T S :=
  fun _ i _ j v => h _ j _ i (swap v)

theorem apart.disjoint (h : apart S T) : Disjoint S T :=
  disjoint_left.mpr fun i p q => h i p i q (self _)

theorem apart.sub (h : apart S T) (p : U ⊆ S) : apart U T :=
  fun _ i => h _ (p i)

theorem entrance (s : S.Nonempty) (h : a ∉ S) :
    ∃ b, around S a b ∧ bank S b := by
  by_contra! e
  obtain ⟨y,d⟩ := s
  have u : around S a y := (everywhere a y).spread (Q := around S a) (.here h) (by
    intro i j _ _ v t
    exact t.next v (fun x => e i t ⟨t.right,j,x,swap v⟩))
  exact u.right d

theorem stay (p : around S a b) (h : a ∈ fill S) : b ∈ fill S :=
  GridOutside.mem.mpr (fun e => GridOutside.mem.mp h (follow p e))

theorem within (p : around S a b) (h : a ∈ fill S) : path (fill S) a b := by
  induction p with
  | here _ => exact .here h
  | next g v k ih => exact Link.next ih v (stay (g.next v k) h)

theorem attached (s : S.Nonempty) (h : a ∈ fill S) : ∃ b ∈ S, path (fill S) a b := by
  by_cases e : a ∈ S
  · exact ⟨a,e,.here h⟩
  obtain ⟨c,p,_,b,d,t⟩ := entrance s e
  exact ⟨b,d,Link.next (within p h) (swap t) (contains S d)⟩

theorem joined (s : S.Nonempty) (c : connected S) : connected (fill S) := by
  intro i x j y
  obtain ⟨u,p,v⟩ := attached s x
  obtain ⟨r,q,w⟩ := attached s y
  exact (v.join (Link.widen (c _ p _ q) (fun _ => @contains S _))).join w.back

theorem bank_part (s : S.Nonempty) (x : a ∉ S) (y : b ∉ S) (h : around S a b) :
    ∃ i j, bank S i ∧ bank S j ∧ around S a i ∧ around S b j ∧ around S i j := by
  obtain ⟨i,u,g⟩ := entrance s x
  obtain ⟨j,v,l⟩ := entrance s y
  exact ⟨i,j,g,l,u,v,(u.back.join h).join v⟩

theorem pass (e : Disjoint S T) (c : connected S) (h : a ∈ S) (k : b ∈ S) :
    around T a b := Link.widen (c _ h _ k) (fun _ u => disjoint_left.mp e u)

theorem either (e : Disjoint S T) (c : connected S) :
    S ⊆ fill T ∨ Disjoint S (fill T) := by
  by_cases t : ∃ x ∈ S, x ∈ fill T
  · obtain ⟨i,q,p⟩ := t
    exact Or.inl fun _ u => stay (pass e c q u) p
  · exact Or.inr (disjoint_left.mpr fun i p q => t ⟨i,p,q⟩)

theorem separate (p : apart S T) (e : Disjoint S (fill T)) : apart S (fill T) :=
  fun _ x _ y h => p _ x _ (leaves y (disjoint_left.mp e x) (swap h)) h

theorem asymmetric (s : S.Nonempty) (e : Disjoint S T) (h : S ⊆ fill T)
    (c : connected T) : Disjoint T (fill S) := by
  refine (either e.symm c).resolve_left ?_
  intro f
  obtain ⟨i,x,g⟩ := exists_max_image S Prod.fst s
  obtain ⟨j,y,k⟩ := raised (h x) (disjoint_left.mp e x)
  obtain ⟨l,z,d⟩ := raised (f y) (disjoint_left.mp e.symm y)
  exact (g l z).not_gt (k.trans d)

theorem nested (s : S.Nonempty) (u : connected S) (v : connected T)
    (p : apart S T) (h : S ⊆ fill T) : fill S ⊆ fill T ∧ apart (fill S) T := by
  have z := (separate p.symm (asymmetric s p.disjoint h v)).symm
  obtain ⟨i,d⟩ := s
  exact ⟨(either z.disjoint (joined ⟨i,d⟩ u)).resolve_right
    (fun e => disjoint_left.mp e (contains S d) (h d)),z⟩

theorem alternative (s : S.Nonempty) (t : T.Nonempty) (u : connected S) (v : connected T)
    (p : apart S T) :
    (fill S ⊆ fill T ∧ apart (fill S) T) ∨
    (fill T ⊆ fill S ∧ apart (fill T) S) ∨ apart (fill S) (fill T) := by
  rcases either p.disjoint u with h|h
  · exact Or.inl (nested s u v p h)
  rcases either p.disjoint.symm v with e|e
  · exact Or.inr (Or.inl (nested t v u p.symm e))
  have j := (separate p.symm e).symm
  have k := (either j.disjoint (joined s u)).resolve_left (by
    intro a
    obtain ⟨i,d⟩ := s
    exact disjoint_left.mp h d (a (contains S d)))
  exact Or.inr (Or.inr (separate j k))

end Dipolar.HullNesting
