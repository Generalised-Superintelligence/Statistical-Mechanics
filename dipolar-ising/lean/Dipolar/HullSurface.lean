module

public import Dipolar.CutSites
public import Dipolar.EntropySurface
public import Thermal.HullTilt

/-!
# Uniform estimates for pressure allocations on the lattice

The two cut errors have the same majorant. Its random part is additive
over crossing hulls, so only a one-site expectation is needed. Neither
a tiling by the region nor a bound on its diameter enters.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.CutSites
open Thermal
open Thermal.Hulls Thermal.HullGas Thermal.HullCut Thermal.HullScore
open Thermal.HullBounds Thermal.PressureAllocation Thermal.SharedCode
open Thermal.CutAverage (gain)
open Thermal.CutEntropy (K)
namespace Dipolar.HullSurface

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {G : Model Site Γ}
variable {D Q : Finset Site} {A : Finset Γ} {c η B r : ℝ}
variable {valid : Finset Site → (Γ → ℝ) → Prop}

def hole (G : Model Site Γ) (D : Finset Site) (A : Finset Γ) := free G D (outer G D A)

def Source (G : Model Site Γ) (Q : Finset Site) (c : ℝ) :=
  ∀ D ⊆ Q, ∀ A, G.legal Q A →
    log (Z G (hole G D A) 0) - K G D (outer G D A) ≤ c * perimeter (hole G D A) ∧
    gain G D (outer G D A) ≤ 2*c * perimeter (hole G D A)

def rate (η c : ℝ) := 2*η + 8*c

def price (G : Model Site Γ) (b w : Γ → ℝ) (η c : ℝ) (g : Γ) :=
  b g + w g + rate η c * size G g

def bound (η c r : ℝ) := 2*c + 18*(r+rate η c)

def majorant (G : Model Site Γ) (D : Finset Site) (b w : Γ → ℝ) (η c : ℝ) (A : Finset Γ) :=
  allowance G D b + total (price G b w η c) (shared G D A) +
    rate η c * (rim D).card + 2*c*perimeter D

omit [Fintype Γ] [DecidableEq Γ] in
theorem mass (u : Local G) (D : Finset Site) (A : Finset Γ) :
    ((D \ hole G D A).card:ℝ) ≤ (rim D).card + total (size G) (shared G D A) := by
  unfold hole total size
  exact_mod_cast blocked u D A

omit [DecidableEq Γ] in
theorem formula (G : Model Site Γ) (D : Finset Site) (A : Finset Γ) (b w : Γ → ℝ) (η c : ℝ) :
    majorant G D b w η c A = allowance G D b +
      total b (shared G D A) + total w (shared G D A) +
      rate η c * ((rim D).card + total (size G) (shared G D A)) + 2*c*perimeter D := by
  simp only [majorant,price,total,sum_add_distrib,← mul_sum]
  ring

variable {b w : Γ → ℝ}

theorem pointwise (u : Local G) (t : Dilute G valid η B) (v : valid Q 0)
    (z : 0 ≤ c) (p : Source G Q c) (n : ∀ g, 0 ≤ b g)
    (s : D ⊆ Q) (q : G.legal Q A) (a : ∀ g ∈ A, |amount G A g| ≤ w g) :
    upperCost G D b A ≤ majorant G D b w η c A ∧
    lowerCost G D A ≤ majorant G D b w η c A := by
  have k : hole G D A ⊆ D := HullCut.subset ..
  have m : (perimeter (hole G D A):ℝ) ≤ perimeter D + 4*((D \ hole G D A).card:ℝ) :=
    by exact_mod_cast CutSites.boundary k
  have d := Thermal.PressureRemoval.compare t (t.restrict v s) k
  have x := abs_le.mp (HullScore.error D A (G := G) (w := w)
    (fun g h => a g (mem_filter.mp (mem_filter.mp h).1).1))
  have y : 0 ≤ allowance G D b := sum_nonneg fun _ _ => SharedCode.nn ..
  have g : 0 ≤ total b (shared G D A) := sum_nonneg fun _ _ => n _
  have e : 0 ≤ rate η c := by have := t.rare; unfold rate; positivity
  have l := mul_le_mul_of_nonneg_left (mass u D A) e
  have f := mul_le_mul_of_nonneg_left m z
  have r := mul_nonneg t.rare (Nat.cast_nonneg (α := ℝ) (D \ hole G D A).card)
  have o := mul_nonneg z (Nat.cast_nonneg (α := ℝ) (D \ hole G D A).card)
  have j := mul_nonneg z (Nat.cast_nonneg (α := ℝ) (perimeter D))
  obtain ⟨i,h⟩ := p D s A q
  rw [formula,upperCost,lowerCost]
  unfold rate at *
  constructor
  · linarith only [h,x.2,l,f,r,j,o]
  · linarith only [i,h,d,x.1,l,f,g,y]

def Affordable (G : Model Site Γ) (Q : Finset Site) (η c r : ℝ) :=
  ∃ b w : Γ → ℝ, (∀ g, 0 ≤ b g) ∧ (∀ g, 0 ≤ w g) ∧
    (∀ A, G.legal Q A → ∀ g ∈ A, |amount G A g| ≤ w g) ∧
    ∀ i, ∑ g ∈ univ.filter (fun g => i ∈ G.body g),
      (exp (-b g) + price G b w η c g * chance G Q 0 g) ≤ r

theorem estimate (u : Local G) (t : Dilute G valid η B) (v : valid Q 0)
    (z : 0 ≤ c) (p : Source G Q c) (n : 0 ≤ r) (a : Affordable G Q η c r)
    (s : D ⊆ Q) :
    ∃ b : Γ → ℝ, HullGas.expect G Q 0 (upperCost G D b) ≤ bound η c r * perimeter D ∧
      HullGas.expect G Q 0 (lowerCost G D) ≤ bound η c r * perimeter D := by
  obtain ⟨b,w,l,f,x,y⟩ := a
  have h : 0 ≤ rate η c := by have := t.rare; unfold rate; positivity
  have bnd : ∀ g, 0 ≤ price G b w η c g := fun g =>
    add_nonneg (add_nonneg (l g) (f g)) (mul_nonneg h (zero_le_one.trans (HullBounds.one G g)))
  have m := CrossingPrice.cost (hits_all u D) bnd (fun i _ => y i)
  have k : ((rim D).card:ℝ) ≤ 18*perimeter D := by exact_mod_cast CutSites.count D
  have g : HullGas.expect G Q 0 (majorant G D b w η c) ≤ bound η c r * perimeter D := by
    have e : majorant G D b w η c = (fun A =>
        allowance G D b + total (price G b w η c) (shared G D A) +
        rate η c * (rim D).card + 2*c*perimeter D) := rfl
    simp only [e,CutAverage.add,CutAverage.constant,bound]
    linarith only [m,mul_le_mul_of_nonneg_right k (add_nonneg n h)]
  exact ⟨b,(CutAverage.mono (fun A lA => (pointwise u t v z p l s lA (x A lA)).1)).trans g,
    (CutAverage.mono (fun A lA => (pointwise u t v z p l s lA (x A lA)).2)).trans g⟩

theorem simultaneous (u : Local G) (t : Dilute G valid η B) (v : valid Q 0)
    (z : 0 ≤ c) (p : Source G Q c) (n : 0 ≤ r) (a : Affordable G Q η c r) :
    ∃ f : Site → ℝ, ∀ D ⊆ Q,
      |log (Z G D 0) - ∑ i ∈ D, f i| ≤ bound η c r * perimeter D :=
  PressureAllocation.simultaneous G Q _ (fun _ s => estimate u t v z p n a s)

end Dipolar.HullSurface
