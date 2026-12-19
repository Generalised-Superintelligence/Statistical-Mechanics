module

public import Dipolar.EraseContour
public import Thermal.RestrictedHull

/-!
# One suppression estimate for all hereditary restrictions

If admitting a body also admits every object inside it, conditioning
on admission is invisible to its fillings. The same probability
bound then applies with no loss in the exponent.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.MarkInteraction Dipolar.StaticField
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullCut Thermal.ConditionalCut
open Thermal.ShapeSum Thermal.FillingCode Thermal.Catalogue

namespace Dipolar.FrozenShape

variable {W Γ Ξ : Type*} [Zero W] [Fintype Γ] [DecidableEq Γ] [DecidableEq Ξ]
variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ} {v r : Site → ℝ}
variable {D Q : Finset Site} {h : Γ → ℝ} {O H : Finset Γ}
variable {s : Γ → Ξ} {n : Ξ → ℕ} {τ : ℝ}

def hereditary (G : Model Site Γ) (Q : Finset Site) (H : Finset Γ) :=
  ∀ g ∈ H, G.body g ⊆ Q ∧ ∀ k, G.body k ⊆ G.body g → k ∈ H

omit [Fintype Γ] in
theorem source_ok (u : System G T m v r) (p : valid m v r G T Q h)
    (j : G.legal Q O) (e : D ⊆ Q) (b : free G D O = D) :
    valid m v r G T D (source G h O) := by
  refine LocalErasure.append u p j e (fun g a => ?_)
  apply disjoint_left.mpr
  intro i c t
  have z : i ∈ free G D O := by rwa [b]
  exact (mem_sdiff.mp z).2 (mem_biUnion.mpr ⟨g,a,G.inside g c⟩)

theorem conditional (u : System G T m v r) (p : valid m v r G T Q h)
    (a : ShapePrice.Suppressed G T m v r s n τ)
    (b : ∀ g k, s g = s k → G.body g = G.body k) (w : hereditary G Q H) :
    rare s n τ (probOf G Q h H) := by
  intro l
  have z : 0 ≤ exp (-τ)^(n l+1) := by positivity
  by_cases t : ∃ g ∈ group s l, g ∈ H
  · obtain ⟨g,x,y⟩ := t
    have r (k) (c : k ∈ group s l) : G.body k = G.body g :=
      b k g ((mem_filter.mp c).2.trans (mem_filter.mp x).2.symm)
    obtain ⟨d,f⟩ := w g y
    refine RestrictedHull.localize r h d f z (fun O e i => ?_)
    exact a (source_ok u p (CutWeights.allowed e).1 d i) l
  push Not at t
  exact (sum_eq_zero fun g a => excluded G Q h H (t g a)).le.trans z

def admit (G : Model Site Γ) (D : Finset Site) (N : ℕ) (A : Finset Site) :=
  univ.filter fun g => G.body g ⊆ D ∧ ((G.body g).card < N ∨ Disjoint (G.body g) A)

omit [DecidableEq Γ] in
theorem closed (G : Model Site Γ) (D : Finset Site) (N : ℕ) (A : Finset Site) :
    hereditary G D (admit G D N A) := by
  intro g e
  obtain ⟨b,c⟩ := (mem_filter.mp e).2
  refine ⟨b,fun k w => mem_filter.mpr ⟨mem_univ _,w.trans b,?_⟩⟩
  exact c.imp (lt_of_le_of_lt (card_le_card w)) (fun x => x.mono_left w)

def affected (G : Model Site Γ) (N : ℕ) (i : Site) :=
  (hit G i).filter fun g => N ≤ (G.body g).card

theorem next (G : Model Site Γ) (D : Finset Site) (N : ℕ) (A : Finset Site) (i : Site) :
    admit G D N (insert i A) = admit G D N A \ affected G N i := by
  ext g
  simp only [admit,affected,hit,mem_sdiff,mem_filter,mem_univ,true_and,
    disjoint_insert_right,not_and,not_le]
  constructor <;> grind

end Dipolar.FrozenShape
