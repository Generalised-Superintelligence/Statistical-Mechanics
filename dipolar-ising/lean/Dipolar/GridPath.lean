module

public import Dipolar.GridPotential

/-!
# Paths in a set of cells

Both coordinates may change by one. Paths are allowed to have
length zero, but their endpoints must belong to the region.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential

namespace Dipolar.GridPath

inductive Link (P : Site → Prop) (a : Site) : Site → Prop
  | here (h : P a) : Link P a a
  | next {b c : Site} (l : Link P a b) (h : close b c) (k : P c) : Link P a c

def path (S : Finset Site) := Link (· ∈ S)
def around (S : Finset Site) := Link (· ∉ S)

variable {S T : Finset Site} {P Q : Site → Prop} {a b c : Site}

theorem Link.left (l : Link P a b) : P a := by
  induction l with
  | here h => exact h
  | next _ _ _ ih => exact ih

theorem Link.right (l : Link P a b) : P b := by
  cases l with
  | here h => exact h
  | next _ _ k => exact k

theorem Link.join (l : Link P a b) (g : Link P b c) : Link P a c := by
  induction g with
  | here _ => exact l
  | next _ h k ih => exact ih.next h k

theorem Link.back (l : Link P a b) : Link P b a := by
  induction l with
  | here h => exact .here h
  | next x h k ih => exact ((here k).next (swap h) x.right).join ih

theorem Link.widen (l : Link P a b) (e : ∀ x, P x → Q x) : Link Q a b := by
  induction l with
  | here h => exact .here (e _ h)
  | next _ h k ih => exact ih.next h (e _ k)

theorem Link.spread (l : Link P a b) (r : Q a)
    (e : ∀ x y, P x → P y → close x y → Q x → Q y) : Q b := by
  induction l with
  | here _ => exact r
  | next p h k ih => exact e _ _ p.right k h ih

theorem Link.const {α : Type*} (l : Link P a b) {f : Site → α}
    (e : ∀ x y, P x → P y → close x y → f x = f y) : f a = f b :=
  l.spread (Q := fun x => f a = f x) rfl (fun x y u v h z => z.trans (e x y u v h))

theorem Link.cross (l : Link P a b) (r : Q a) (t : ¬Q b) :
    ∃ x y, P x ∧ P y ∧ Q x ∧ ¬Q y ∧ close x y ∧ Link P a x := by
  induction l with
  | here _ => exact (t r).elim
  | @next x y p h k ih =>
    by_cases u : Q x
    · exact ⟨x,y,p.right,k,u,t,h,p⟩
    exact ih u

theorem path_iff (e : a ∈ S) : path S a b ↔ Relation.ReflTransGen (CutSites.adjacent S) a b := by
  constructor
  · intro l
    induction l with
    | here _ => exact .refl
    | next p h k ih => exact ih.tail ⟨p.right,k,h⟩
  · intro l
    induction l with
    | refl => exact .here e
    | tail _ h ih => exact Link.next ih h.2.2 h.2.1

def connected (S : Finset Site) := ∀ a ∈ S, ∀ b ∈ S, path S a b

theorem connected_iff : connected S ↔ CutSites.joins S :=
  forall_congr' fun _ => forall_congr' fun h => forall_congr' fun _ =>
    forall_congr' fun _ => path_iff h

theorem Link.horizontal (y x z : ℤ)
    (h : ∀ i, min x z ≤ i → i ≤ max x z → P (i,y)) : Link P (x,y) (z,y) := by
  have forward (a b : ℤ) (d : a ≤ b) (p : ∀ i, a ≤ i → i ≤ b → P (i,y)) :
      Link P (a,y) (b,y) := by
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b-a).toNat,by omega⟩
    clear d
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at *
      exact .here (p _ le_rfl le_rfl)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc] at p ⊢
      exact (ih (fun i u v => p i u (by omega))).next (by simp [coord]) (p _ (by omega) le_rfl)
  rcases le_total x z with u|u
  · exact forward x z u (fun i a b => h i (by omega) (by omega))
  · exact (forward z x u (fun i a b => h i (by omega) (by omega))).back

theorem Link.vertical (x y z : ℤ)
    (h : ∀ i, min y z ≤ i → i ≤ max y z → P (x,i)) : Link P (x,y) (x,z) := by
  have forward (a b : ℤ) (d : a ≤ b) (p : ∀ i, a ≤ i → i ≤ b → P (x,i)) :
      Link P (x,a) (x,b) := by
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b-a).toNat,by omega⟩
    clear d
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at *
      exact .here (p _ le_rfl le_rfl)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc] at p ⊢
      exact (ih (fun i u v => p i u (by omega))).next (by simp [coord]) (p _ (by omega) le_rfl)
  rcases le_total y z with u|u
  · exact forward y z u (fun i a b => h i (by omega) (by omega))
  · exact (forward z y u (fun i a b => h i (by omega) (by omega))).back

theorem everywhere (a b : Site) : Link (fun _ => True) a b :=
  (Link.horizontal a.2 a.1 b.1 (fun _ _ _ => trivial)).join
    (Link.vertical b.1 a.2 b.2 (fun _ _ _ => trivial))

end Dipolar.GridPath
