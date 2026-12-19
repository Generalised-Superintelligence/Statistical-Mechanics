module

public import Lattice.LevelExchange
public import Lattice.LevelMid
public import Lattice.LevelInverse

/-! Existence of the smooth exchange near a regular periodic energy level. -/

@[expose] public section
noncomputable section
open scoped Classical ContDiff
open Lattice.LevelBand
namespace Lattice.LevelExchange

variable {d : Type*} [Fintype d] {f : E d → ℝ}

theorem exists_swap (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) :
    ∃ ε > 0, ∃ H, Swap f ε H := by
  obtain ⟨K,C,hC,hK,he,hfix,henergy,hder,hdisp⟩ := LevelMid.exists_K hf hp hreg
  obtain ⟨δ,hδ,ε,hε,hi,hcover,hder'⟩ :=
    LevelInverse.exists_band hf.continuous hp hK he hfix hder hdisp
  obtain ⟨H,hH⟩ := exists_swap_of_K hf.continuous hp hK he henergy hδ hε hi hcover hder'
  exact ⟨ε,hε,H,hH⟩

#print axioms exists_swap

end Lattice.LevelExchange
