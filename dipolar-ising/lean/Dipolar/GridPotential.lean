module

public import Dipolar.CutSites

/-!
# Integrating a closed edge increment on the square grid

Integrate first along the horizontal axis, then along columns.
The plaquette relation propagates the horizontal differences.
For increments closed on triangles this also gives the diagonals.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.CutSites
namespace Dipolar.GridPotential

def close (a b : Site) := b-a ∈ moves
def side (a b : Site) := close a b ∧ (a.1 = b.1 ∨ a.2 = b.2)

theorem coord (a b : Site) : close a b ↔
    (-1 ≤ b.1-a.1 ∧ b.1-a.1 ≤ 1) ∧ (-1 ≤ b.2-a.2 ∧ b.2-a.2 ≤ 1) := by
  simp [close,moves]

theorem swap {a b : Site} (h : close a b) : close b a := by
  rw [coord] at *
  omega

theorem reverse {a b : Site} (h : side a b) : side b a :=
  ⟨swap h.1,h.2.imp Eq.symm Eq.symm⟩

theorem self (a : Site) : close a a := by simp [coord]

def primitive (g : ℤ → ℝ) (x : ℤ) :=
  ∑ i ∈ Ico 0 x, g i - ∑ i ∈ Ico x 0, g i

theorem advance (g : ℤ → ℝ) (x : ℤ) : primitive g (x+1) - primitive g x = g x := by
  unfold primitive
  by_cases h : 0 ≤ x
  · have a : Ico (x+1) 0 = ∅ := Ico_eq_empty_of_le (by omega)
    have b : Ico x 0 = ∅ := Ico_eq_empty_of_le h
    have d : Ico 0 (x+1) = insert x (Ico 0 x) := by
      ext i; simp only [mem_Ico,mem_insert]; omega
    rw [a,b,d,sum_insert (by simp)]
    simp
  · have a : Ico 0 (x+1) = ∅ := Ico_eq_empty_of_le (by omega)
    have b : Ico 0 x = ∅ := Ico_eq_empty_of_le (by omega)
    have d : Ico x 0 = insert x (Ico (x+1) 0) := by
      ext i; simp only [mem_Ico,mem_insert]; omega
    rw [a,b,d,sum_insert (by simp),sum_empty]
    ring

variable {E : Site → Site → ℝ}

def closed (E : Site → Site → ℝ) :=
  ∀ a b c, close a b → close b c → close a c → E a b + E b c = E a c

def value (E : Site → Site → ℝ) (a : Site) :=
  primitive (fun i => E (i,0) (i+1,0)) a.1 +
  primitive (fun j => E (a.1,j) (a.1,j+1)) a.2

theorem vertical (E : Site → Site → ℝ) (x y : ℤ) :
    value E (x,y+1) - value E (x,y) = E (x,y) (x,y+1) := by
  simp only [value,add_sub_add_left_eq_sub]
  exact advance _ _

theorem horizontal (h : closed E) (x y : ℤ) :
    value E (x+1,y) - value E (x,y) = E (x,y) (x+1,y) := by
  have step (j : ℤ) : value E (x+1,j) - value E (x,j) - E (x,j) (x+1,j) =
      value E (x+1,j+1) - value E (x,j+1) - E (x,j+1) (x+1,j+1) := by
    have a := h (x,j) (x+1,j) (x+1,j+1) (by simp [coord]) (by simp [coord]) (by simp [coord])
    have b := h (x,j) (x,j+1) (x+1,j+1) (by simp [coord]) (by simp [coord]) (by simp [coord])
    linarith only [a,b,vertical E x j,vertical E (x+1) j]
  induction y using Int.induction_on with
  | zero =>
    simp only [value,show ∀ f, primitive f 0 = 0 by simp [primitive],add_zero]
    exact advance _ _
  | succ i ih => linarith only [ih,step i]
  | pred i ih =>
    have t := step (-↑i-1)
    rw [sub_add_cancel] at t
    linarith only [ih,t]

theorem axial (h : closed E) {a b : Site} (p : side a b) :
    value E b - value E a = E a b := by
  have e := h a a a (self a) (self a) (self a)
  have d := h a b a p.1 (swap p.1) (self a)
  rcases a with ⟨x,y⟩
  rcases b with ⟨s,t⟩
  simp only [side,coord] at p
  rcases show (s = x ∧ t = y) ∨ (s = x+1 ∧ t = y) ∨ (x = s+1 ∧ t = y) ∨
      (s = x ∧ t = y+1) ∨ (s = x ∧ y = t+1) from by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linarith only [e]
  · exact horizontal h _ _
  · linarith only [e,d,horizontal h s t]
  · exact vertical E _ _
  · linarith only [e,d,vertical E s t]

theorem difference (h : closed E) {a b : Site} (p : close a b) :
    value E b - value E a = E a b := by
  let c : Site := (b.1,a.2)
  have u : side a c := ⟨(coord ..).mpr ⟨((coord ..).mp p).1,by simp [c]⟩,Or.inr rfl⟩
  have v : side c b := ⟨(coord ..).mpr ⟨by simp [c],((coord ..).mp p).2⟩,Or.inl rfl⟩
  linarith only [axial h u,axial h v,h a c b u.1 v.1 p]

end Dipolar.GridPotential
