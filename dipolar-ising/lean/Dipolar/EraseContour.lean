module

public import Dipolar.HoleSwap

/-!
# A one-contour induction without joint occurrence estimates

For a prescribed shape, remove all other objects by conditioning,
peel the smaller holes, and compare with the old ensemble on its
body. This is the probability estimate used by the entropy proof.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.StaticField Dipolar.MarkInteraction
open Dipolar.ErasureCost Dipolar.HoleSwap
open Thermal Thermal.Hulls Thermal.HullGas Thermal.ShapeSum Thermal.Cavity

namespace Dipolar.EraseContour

variable {W Λ Ω Γ Ξ : Type*} [Zero W] [Fintype Γ] [DecidableEq Γ] [DecidableEq Ξ]
variable {m : W → ℝ} {v r : Site → ℝ} {c d M τ B C : ℝ} {a : Λ → ℝ}
variable {P R : Family W Λ Ω} {G : Model Site Γ} {T : Γ → Site → W}
variable {s : Γ → Ξ} {n : Ξ → ℕ} {F : Ξ → Finset Site} {q : Λ}

def outer (G : Model Site Γ) (T : Γ → Site → W) (D : Finset Site)
    (f : Site → W → ℝ) : Table (Finset Γ) :=
  ⟨plans G D,HullGas.score G (StaticField.score G T f)⟩

def energy (G : Model Site Γ) (T : Γ → Site → W) (f : Site → W → ℝ) (g : Γ) :=
  G.cost g + StaticField.score G T f g

structure Surgery (G : Model Site Γ) (T : Γ → Site → W) (m : W → ℝ)
    (v r : Site → ℝ) (s : Γ → Ξ) (F : Ξ → Finset Site) (n : Ξ → ℕ)
    (R : Family W Λ Ω) (q : Λ) (a : Λ → ℝ) (B C d M : ℝ) : Prop where
  region : ∀ g, G.body g = F (s g)
  budget : ∀ i, (group s i).Nonempty → d * (F i).card ≤ M
  erase : ∀ i, (group s i).Nonempty → ∀ f, allowed m v r (F i) f →
    embeds (R q (F i) f).states (R q (F i) f).score (outer G T (F i) f) 0
  holes : ∀ i, (group s i).Nonempty → ∀ f, allowed m v r (F i) f →
    ∃ g l, Plan (F i) l ((n i+1:ℕ):ℝ) C ∧
      energy G T f g ≤ -B*((n i+1:ℕ):ℝ) + (l.map (offset a q)).sum ∧
      peel (choices R m v r) (energy G T f) g l (group s i)

theorem suppression (u : System G T m v r) (old : Previous P m v r a c)
    (step : Near P R m v r d) (w : Surgery G T m v r s F n R q a B C d M)
    (pay : τ + c*C + 2*M ≤ B) (b : 0 ≤ M) :
    ShapePrice.Suppressed G T m v r s n τ := by
  apply LocalErasure.suppress u w.region
  intro i h f t
  obtain ⟨g,l,k,z,p⟩ := w.holes i h f t
  have e := lower old step q _ f t (w.erase i h f t)
  have a := estimate (old.excess q) old.positive step.pos b k (w.budget i h)
    pay z p (fun j _ U m => HoleSwap.upper old step j U m) e
  have live : (outer G T (F i) f).states.Nonempty := ⟨∅,HullGas.empty ..⟩
  rw [recover live,mul_comm (-τ),exp_nat_mul] at a
  exact a

end Dipolar.EraseContour
