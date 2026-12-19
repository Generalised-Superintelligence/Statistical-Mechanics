module

public import Dipolar.NeutralStencil

/-!
# Localization of the full inverse-cube Hamiltonian

At every exchange other than the accumulation point, the energy of
an arbitrary finite change is the sum of a finite-range interaction
and an arbitrarily weak interaction between local defects. The same
core works for every reference pattern and all alterations. No
Fourier interpolation or contour hypothesis enters this statement.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.PatternTable Dipolar.PeriodizeChange Dipolar.DefectChannels
open Dipolar.FiniteChange Dipolar.TailSplit
open Dipolar.PeriodPath (Move east north)

namespace Dipolar.LocalizedEnergy

def stencil (n : ℕ) : Finset Site :=
  SpectralLaw.box n ∪ {0,east (n+1),-east (n+1),north (n+1),-north (n+1)}

variable {n : ℕ} {J κ : ℝ} {x y : Config} {D F : Finset Site}

theorem covered (w : ∀ x, listed J x → clean (SpectralLaw.box n) (n+1) x)
    (r : (↑D : Set Site) = sites (listed J) (stencil n) y) :
    supported (SpectralLaw.box n) (n+1) D y := by
  intro i hi
  have v : i ∉ sites (listed J) (stencil n) y := by
    rw [← r]
    exact hi
  change ¬ ∀ q, listed J q → ∃ a ∈ stencil n, shift i y a ≠ q a at v
  push Not at v
  obtain ⟨q,h,e⟩ := v
  have u (a : Site) (g : a ∈ stencil n) : spin (i+a) y = spin (0+a) q := by
    rw [zero_add,add_comm,← spin_shift]
    simp [spin,e _ g]
  constructor
  · have z := (w q h 0).1
    rw [FilteredPairs.mean] at z ⊢
    exact Eq.trans (congrArg (fun s : ℝ => s / (SpectralLaw.box n).card)
      (sum_congr rfl (fun a ha => u a (mem_union_left _ ha)))) z
  · intro a g
    have k : a ∈ stencil n := by
      rcases g with rfl|rfl|rfl|rfl <;> simp [stencil]
    have t := u 0 (by simp [stencil])
    rw [add_zero,add_zero] at t
    rw [FilteredPairs.step,u a k,t]
    exact (w q h 0).2 a g

def Split (J : ℝ) (n : ℕ) (κ : ℝ) (B : Finset Site) :=
  ∀ x, listed J x → ∀ F y, Agrees F x y →
    ∃ D : Finset Site, (↑D : Set Site) = sites (listed J) (stencil n) y ∧
      supported (SpectralLaw.box n) (n+1) D y ∧
      difference J F x y = localPart Exponent.cube J (Nat.succ_pos n) (SpectralLaw.box n) B (loss F x y) +
        longPart Exponent.cube (Nat.succ_pos n) (SpectralLaw.box n) B D y ∧
      |longPart Exponent.cube (Nat.succ_pos n) (SpectralLaw.box n) B D y| ≤ κ * D.card / 16 ∧
      15 * κ * D.card / 16 ≤ localPart Exponent.cube J (Nat.succ_pos n) (SpectralLaw.box n) B (loss F x y)

theorem localization (h : J ≠ Moments.threshold) :
    ∃ n : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ B : Finset Site, ∀ C : Finset Site, B ⊆ C →
        (∑' a : ↥((C : Set Site)ᶜ), budget Exponent.cube (SpectralLaw.box n) a) < ε ∧ Split J n κ C := by
  obtain ⟨n,w⟩ := NeutralStencil.all J
  obtain ⟨κ,p,g⟩ := Peierls.all h (stencil n)
  refine ⟨n,κ,p,fun ε e => ?_⟩
  obtain ⟨B,b⟩ := tail Exponent.cube (SpectralLaw.point n) (lt_min e (show 0 < κ/8 by positivity))
  refine ⟨B,fun C c => ⟨(b C c).trans_le (min_le_left ..),fun x hx F y v => ?_⟩⟩
  obtain ⟨f,a⟩ := g x hx F y v
  let D := f.toFinset
  have d : (↑D : Set Site) = sites (listed J) (stencil n) y := f.coe_toFinset
  have t := covered w d
  have u := TailSplit.identity Exponent.cube (Nat.succ_pos n) (SpectralLaw.point n) J C (w x hx) t v
  have r : |longPart Exponent.cube (Nat.succ_pos n) (SpectralLaw.box n) C D y| ≤ κ * D.card / 16 := by
    have z := (b C c).trans_le (min_le_right ..)
    exact (small Exponent.cube _ (SpectralLaw.point n) C D y).trans (by
      linarith only [mul_le_mul_of_nonneg_right z.le (Nat.cast_nonneg (α := ℝ) D.card)])
  refine ⟨D,d,t,u,r,?_⟩
  rw [← d,Set.ncard_coe_finset] at a
  change difference J F x y = _ at u
  linarith only [a,u,(abs_le.mp r).2]

end Dipolar.LocalizedEnergy
