module

public import Dipolar.CellInsertion

/-!
# From counted defects to the bulk pressure

The lists can depend on the domain. We only ask that the discrepancy
in the count be bounded by a constant times its edge perimeter.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.CellLabels Dipolar.OuterTile Dipolar.CellScore Dipolar.CellTest
open Dipolar.StripStep Dipolar.TunedStrip Dipolar.ShapeRecord
open Thermal Thermal.FillingCode Thermal.SecantRoot Thermal.FirstLevel
open scoped Classical
open Dipolar.CellInsertion
namespace Dipolar.LevelDensity

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable [Fintype A] {E : Input M W Ω} {z : ℕ → ℝ} {w α x y ρ : ℝ} {m : ℕ}
  {q : Λ}

def count (P : Weights M W) (q : Λ) (m : ℕ) (x y ρ : ℝ) :=
  ∃ C : ℝ, ∀ D : Finset Site, ∃ S : Finset (Cargo M q D),
    |(S.card:ℝ) - D.card * ρ| ≤ C * perimeter D ∧
    (∀ g ∈ S, g.S.card ≤ m ∧ CellGas.cost P g = x) ∧
    (∀ g : Cargo M q D, g.S.card ≤ m → g ∉ S → CellGas.cost P g ≤ y)

def interval (E : Input M W Ω) (m : ℕ) (α x y ρ p : ℝ) :=
  ρ * exp (x-offset E m) ≤ p ∧ p ≤ ρ * exp (x+offset E m) + expense E m α y

variable (b : Estimates E) (r : Roots (data E) z w)
include b r

theorem bulk (t₀ : 0 ≤ α) (e₀ : ratio (rate A) α < 1)
    (e : ratio (rate A) (E.τ/2) < 1) (c : count (E.P 0) q m x y ρ) {p : ℝ}
    (h : ∀ D : Finset Site,
      |FinalPressure.free (data E) w q D 0 - D.card*p| ≤ E.c*perimeter D) :
    interval E m α x y ρ p := by
  obtain ⟨C,k⟩ := c
  constructor
  · rw [← sub_nonpos]
    refine BulkLimit.vanishing (c := E.c + C*exp (x-offset E m)) (fun D => ?_)
    obtain ⟨S,v,a,f⟩ := k D
    have j := (CellInsertion.estimate b r q D t₀ e₀ e a f).1
    have l := mul_le_mul_of_nonneg_right (abs_le.mp v).1 (exp_pos (x-offset E m)).le
    linarith only [l,j,(abs_le.mp (h D)).2]
  rw [← sub_nonpos]
  refine BulkLimit.vanishing (c := E.c + C*exp (x+offset E m)) (fun D => ?_)
  obtain ⟨S,v,a,f⟩ := k D
  have j := (CellInsertion.estimate b r q D t₀ e₀ e a f).2
  have l := mul_le_mul_of_nonneg_right (abs_le.mp v).2 (exp_pos (x+offset E m)).le
  linarith only [l,j,(abs_le.mp (h D)).1]

theorem both (t₀ : 0 ≤ α) (e₀ : ratio (rate A) α < 1)
    (e : ratio (rate A) (E.τ/2) < 1) {q₀ q₁ : Λ} {ρ₀ ρ₁ : ℝ}
    (a : E.phase q₀ = false) (d : E.phase q₁ = true)
    (s : count (E.P 0) q₀ m x y ρ₀) (t : count (E.P 0) q₁ m x y ρ₁) :
    ∃ p, interval E m α x y ρ₀ p ∧ interval E m α x y ρ₁ (p-w) := by
  choose v h k using r.balance
  obtain ⟨p,l⟩ := FinalPressure.common b.rates (CellTest.tests b) r (CellTest.stable E) h k
  have y (D : Finset Site) : StaticField.allowed E.m E.v E.r D 0 := by
    have u := CellGas.system q₀ D 0 (E.fields w)
    exact StaticField.zero u.main (MarkInteraction.shorter u) E.m D
  refine ⟨p,bulk b r t₀ e₀ e s (fun D => ?_),bulk b r t₀ e₀ e t (fun D => ?_)⟩
  · have z := l q₀ D 0 (y D)
    change |FinalPressure.free (data E) w q₀ D 0 + D.card*(if E.phase q₀ then w else 0) -
      D.card*p| ≤ E.c*perimeter D at z
    simpa only [a,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero] using z
  have z := l q₁ D 0 (y D)
  change |FinalPressure.free (data E) w q₁ D 0 + D.card*(if E.phase q₁ then w else 0) -
    D.card*p| ≤ E.c*perimeter D at z
  rw [d,ite_eq_left rfl] at z
  rw [mul_sub,sub_sub_eq_add_sub]
  exact z

end Dipolar.LevelDensity
