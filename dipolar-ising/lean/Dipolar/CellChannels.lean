module

public import Dipolar.CellScore

/-!
# From a pair potential on marks to the two moment bounds

Separate a linear term in the observation mark from the remainder.
Summing over any group of exterior sites preserves the source bounds.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridOutside Dipolar.CellLabels
open Dipolar.SingleBody Dipolar.OuterTile Dipolar.BoundaryBudget Dipolar.CellScore
open scoped Classical

namespace Dipolar.CellChannels

variable {A Λ W : Type} [Zero W] {M : CellLabels.System A Λ}
variable {P : Weights M W} {m : W → ℝ} {v r : Site → ℝ}

structure Bounds (P : Weights M W) (m : W → ℝ) (v r : Site → ℝ) where
  main : BoundaryBudget.Finite v
  nn : ∀ i, 0 ≤ r i
  short : Summable (fun i => LatticeDecay.scale i * r i)
  norm : ∀ i a, |m (P.mark i a)| ≤ 1
  empty : m 0 = 0
  gain : Site → Site → A → ℝ
  large : ∀ i j a, |gain i j a| ≤ matrix v i j
  small : ∀ i j a w, |P.pair i j w (P.mark j a) - gain i j a * m w| ≤ matrix r i j

variable (u : Bounds P m v r)

def coefficient (D : Finset Site) (x : Site → A) (i : Site) :=
  ∑ j ∈ D, u.gain i j (x j)

include u

theorem short : BoundaryBudget.Finite r := fromFirst u.nn u.short

theorem main (D : Finset Site) (x : Site → A) (i : Site) :
    |coefficient u D x i| ≤ ∑ j ∈ D, matrix v i j :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => u.large ..)

theorem rest (D : Finset Site) (x : Site → A) (i : Site) (w : W) :
    |CellScore.row P x D i w - coefficient u D x i*m w| ≤ ∑ j ∈ D, matrix r i j := by
  rw [coefficient,sum_mul,CellScore.row,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => u.small ..)

theorem exterior {D E : Finset Site} {f : CellScore.Field W} (p : StaticField.allowed m v r D f)
    (e : E ⊆ D) (x : Site → A) :
    StaticField.allowed m v r E (f + CellScore.row P x (D \ E)) := by
  intro i h
  obtain ⟨a,t,b,d⟩ := p i (e h)
  refine ⟨by simp [CellScore.row,P.vanish,a],t+coefficient u (D \ E) x i,?_,fun w => ?_⟩
  · exact (abs_add_le ..).trans ((add_le_add b (main u _ x i)).trans
      (budget u.main e (Subset.refl _) i))
  simp only [Pi.add_apply,add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (d w) (rest u _ x i w)).trans
    (budget (short u) e (Subset.refl _) i))

theorem cell (i j : Site) (a b : A) :
    |P.pair i j (P.mark i a) (P.mark j b)| ≤ matrix (v+r) i j := by
  have h := u.small i j b (P.mark i a)
  have g : |u.gain i j b*m (P.mark i a)| ≤ matrix v i j := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (u.norm i a)).trans (u.large i j b)
  change _ ≤ matrix v i j + matrix r i j
  rw [abs_le] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem energy (D : Finset Site) (x : Site → A) :
    |between P x D x D| ≤ D.card * mass (v+r) := by
  have b := together u.main (short u)
  unfold between CellScore.row
  apply (abs_sum_le_sum_abs ..).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun i _ => (abs_sum_le_sum_abs ..).trans ?_)
  exact (sum_le_sum (fun j _ => cell u i j (x i) (x j))).trans (BoundaryBudget.row b i D)

end Dipolar.CellChannels
