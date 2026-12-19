module

public import Dipolar.RestrictedPressure
public import Thermal.WholeHull

/-!
# Reducing uniform contour suppression to a ratio on the hull

Each decorated contour is tested against all configurations on its
own body. Configurations outside are accounted for by the same class
of allowed tables, even when the exterior of the original domain
already contributed a nonzero field.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.StaticField Dipolar.MarkInteraction
open Thermal Thermal.Hulls Thermal.HullGas Thermal.HullCut Thermal.ConditionalCut
open Thermal.ShapeSum

namespace Dipolar.LocalErasure

variable {W Γ Λ : Type*} [Zero W] [DecidableEq Λ] [Fintype Γ] [DecidableEq Γ]
variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ} {v r : Site → ℝ}
variable {D Q : Finset Site} {h : Γ → ℝ} {O : Finset Γ}
variable {s : Γ → Λ} {n : Λ → ℕ} {τ : ℝ}
variable (u : System G T m v r)

omit [Fintype Γ] in
include u in
theorem append (t : valid m v r G T Q h) (l : G.legal Q O) (a : D ⊆ Q)
    (b : ∀ g ∈ O, Disjoint (G.body g) D) :
    valid m v r G T D (source G h O) := by
  induction O using Finset.induction_on generalizing D with
  | empty =>
    rw [show source G h ∅ = h by ext; simp [source,HullScore.influence,total]]
    exact StaticField.restrict u.main (shorter u) t a
  | @insert g A e ih =>
    have m := mem_insert_self g A
    have x := b g m
    have k := ih (Model.reduce l (subset_insert ..)) (union_subset a (l.1 g m))
      (fun j p => disjoint_union_right.mpr ⟨b _ (mem_insert_of_mem p),
        Model.separate l (mem_insert_of_mem p) m (by rintro rfl; contradiction)⟩)
    have q := MarkInteraction.append u k (subset_union_left (s₁ := D) (s₂ := G.body g))
      (g := g) (fun i y => mem_sdiff.mpr ⟨mem_union_right _ y,disjoint_left.mp x y⟩)
      (t := 1) (by norm_num)
    rw [show source G h (insert g A) = shift (source G h A) (G.link g) 1 by
      ext j; simp only [source,HullScore.influence,total,Pi.add_apply,shift,sum_insert e,one_mul]
      rw [G.symmetric j g]; ring]
    exact q

def ratio (G : Model Site Γ) (T : Γ → Site → W) (m : W → ℝ) (v r : Site → ℝ)
    (s : Γ → Λ) (F : Λ → Finset Site) (n : Λ → ℕ) (τ : ℝ) :=
  ∀ l, (group s l).Nonempty → ∀ f, allowed m v r (F l) f →
    ∑ g ∈ group s l, exp (G.cost g + StaticField.score G T f g) ≤
      exp (-τ)^(n l+1) * Z G (F l) (StaticField.score G T f)

include u in
theorem suppress {F : Λ → Finset Site} (b : ∀ g, G.body g = F (s g))
    (p : ratio G T m v r s F n τ) : ShapePrice.Suppressed G T m v r s n τ := by
  intro Q h t l
  have z : 0 ≤ exp (-τ)^(n l + 1) := by positivity
  by_cases d : (group s l).Nonempty
  · have e (g) (a : g ∈ group s l) : G.body g = F l := by rw [b,(mem_filter.mp a).2]
    by_cases sub : F l ⊆ Q
    case neg =>
      exact (sum_eq_zero fun g m => Occupancy.off G _ _ (by rw [e g m]; exact sub)).le.trans z
    refine WholeHull.localize e h z ?_
    intro O y w
    obtain ⟨A,k⟩ := y
    have j : G.legal Q O := (CutWeights.allowed ⟨A,k⟩).1
    have v : ∀ g ∈ O, Disjoint (G.body g) (F l) := by
      intro g m
      apply disjoint_left.mpr
      intro i c y
      have z : i ∈ free G (F l) O := by rwa [w]
      exact (mem_sdiff.mp z).2 (mem_biUnion.mpr ⟨g,m,G.inside g c⟩)
    obtain ⟨f,r,t'⟩ := append u t j sub v
    rw [DomainField.partition t']
    refine le_trans (le_of_eq ?_) (p l d f r)
    exact sum_congr rfl fun g m => by rw [t' _ (e g m).subset]
  rw [not_nonempty_iff_eq_empty.mp d,sum_empty]
  exact z

end Dipolar.LocalErasure
