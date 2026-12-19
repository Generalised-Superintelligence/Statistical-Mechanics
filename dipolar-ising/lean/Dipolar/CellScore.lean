module

public import Dipolar.PeelRecord
public import Dipolar.MarkInteraction

/-!
# Log weights of compatible cells

At a regular cell the local term is the pure log weight and
the mark vanishes. Interactions act only through marks. The
site functions can depend on absolute position.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridOutside Dipolar.CellLabels
open Dipolar.SingleBody Dipolar.OuterTile Dipolar.BoundaryBudget
open scoped Classical

namespace Dipolar.CellScore

variable {A Λ W : Type} [Zero W]

structure Weights (M : CellLabels.System A Λ) (W : Type) [Zero W] where
  localTerm : Site → A → ℝ
  pure : Λ → ℝ
  label : ∀ q i, localTerm i (M.pure q i) = pure q
  mark : Site → A → W
  clean : ∀ q i, mark i (M.pure q i) = 0
  pair : Site → Site → W → W → ℝ
  sym : ∀ i j x y, pair i j x y = pair j i y x
  vanish : ∀ i j x, pair i j 0 x = 0

variable {M : CellLabels.System A Λ} (P : Weights M W)

abbrev Field (W : Type) := Site → W → ℝ

def row (x : Site → A) (D : Finset Site) (i : Site) (w : W) :=
  ∑ j ∈ D, P.pair i j w (P.mark j (x j))

def between (x : Site → A) (D : Finset Site) (y : Site → A) (E : Finset Site) :=
  ∑ i ∈ D, row P y E i (P.mark i (x i))

def single (q : Λ) (x : Site → A) (f : Field W) (i : Site) :=
  P.localTerm i (x i) - P.pure q + f i (P.mark i (x i))

def score (q : Λ) (x : Site → A) (D : Finset Site) (f : Field W) :=
  (∑ i ∈ D, single P q x f i) + between P x D x D / 2

theorem right (i j : Site) (x : W) : P.pair i j x 0 = 0 := by rw [P.sym,P.vanish]

theorem sym (x : Site → A) (D : Finset Site) (y : Site → A) (E : Finset Site) :
    between P x D y E = between P y E x D := by
  unfold between row
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => P.sym ..

theorem add_field (q : Λ) (x : Site → A) (D : Finset Site) (f g : Field W) :
    score P q x D (f+g) = score P q x D f + ∑ i ∈ D, g i (P.mark i (x i)) := by
  unfold score single
  simp only [Pi.add_apply,← add_assoc,sum_add_distrib]
  ring

theorem field_eq (q : Λ) (x : Site → A) (D : Finset Site) (f : Field W) :
    score P q x D f = score P q x D 0 + ∑ i ∈ D, f i (P.mark i (x i)) := by
  simpa only [zero_add] using add_field P q x D 0 f

theorem pure_zero (q : Λ) (D : Finset Site) (f : Field W) (h : ∀ i ∈ D, f i 0 = 0) :
    score P q (M.pure q) D f = 0 := by
  unfold score single between row
  rw [sum_eq_zero (fun i e => by rw [P.label,P.clean,h i e]; ring)]
  simp [P.clean,P.vanish]

variable {D E : Finset Site} {x y : Site → A}

theorem row_agrees (p : ∀ i ∈ E, x i = y i) (i : Site) (w : W) :
    row P x E i w = row P y E i w := sum_congr rfl fun j t => by rw [p j t]

theorem congr (p : ∀ i ∈ D, x i = y i) (q : Λ) (f : Field W) :
    score P q x D f = score P q y D f := by
  unfold score single between
  congr 1
  · exact sum_congr rfl fun i u => by rw [p i u]
  · congr 1
    exact sum_congr rfl fun i u => by rw [p i u,row_agrees P p]

theorem part (q : Λ) (x : Site → A) (f : Field W) (e : E ⊆ D) :
    score P q x D f = score P q x (D \ E) f + score P q x E (f + row P x (D \ E)) := by
  have sum (i : Site) (w : W) :
      row P x D i w = row P x (D \ E) i w + row P x E i w :=
    (sum_sdiff e).symm
  have mass : between P x D x D =
      between P x (D \ E) x (D \ E) + between P x E x E + 2*between P x E x (D \ E) := by
    have l := sym P x (D \ E) x E
    unfold between at l ⊢
    rw [← sum_sdiff e]
    simp_rw [sum,sum_add_distrib]
    linarith only [l]
  rw [add_field]
  unfold score
  rw [mass,← sum_sdiff e]
  unfold between
  ring

theorem reference (q r : Λ) (x : Site → A) (E : Finset Site) (f : Field W) :
    score P q x E f = score P r x E f + E.card*(P.pure r-P.pure q) := by
  have h (i : Site) : single P q x f i = single P r x f i + (P.pure r-P.pure q) := by
    unfold single; ring
  unfold score
  simp only [h,sum_add_distrib,sum_const,nsmul_eq_mul]
  ring

theorem remove (q r : Λ) (x : Site → A) (f : Field W) (e : E ⊆ D)
    (h : ∀ i ∈ E, f i 0 = 0) :
    score P q x D f = score P q (HoleCut.clear M x r E) D f +
      score P r (crop M x r E) E (f + row P (HoleCut.clear M x r E) (D \ E)) := by
  let y := HoleCut.clear M x r E
  have outside (i) (a : i ∈ D \ E) : y i = x i := by simp [y,HoleCut.clear,(mem_sdiff.mp a).2]
  have inside (i) (a : i ∈ E) : y i = M.pure r i := by simp [y,HoleCut.clear,a]
  have field : row P y (D \ E) = row P x (D \ E) := by
    funext i w; exact row_agrees P outside i w
  have z (i) (a : i ∈ E) : (f + row P y (D \ E)) i 0 = 0 := by simp [h i a,row,P.vanish]
  have t := pure_zero P r E _ z
  rw [part P q x f e,part P q y f e,congr P outside,congr P inside,
    reference P q r (M.pure r),t,field,reference P q r x E,
    congr P (x := crop M x r E) (y := x) (fun _ a => on_body M x r a)]
  ring

end Dipolar.CellScore
