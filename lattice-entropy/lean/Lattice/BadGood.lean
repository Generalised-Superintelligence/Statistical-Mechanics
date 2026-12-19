module

public import Lattice.BadGoodEstimate
public import Lattice.BadCell

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Rescale Lattice.ConvexSample Lattice.Atoms

namespace Lattice.BadGood

variable {d : Type*} [Fintype d] [Nonempty d]

/-- One can sample a smooth bounded open cut at arbitrarily large
integer scales with any prescribed finite collection of exit-count
statistics near their shift averages. The selected sample persists
throughout an open neighborhood of the chosen shift. -/
theorem exists_stable_good (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) (H : Finset (d → ℤ)) :
    ∃ n : ℕ, K < n ∧ ∃ t : d → ℝ, ∃ A : Finset (d → ℤ),
      (∀ᶠ s in 𝓝 t, ∀ m, m ∈ A ↔ latticeCast m+s ∈ (n:ℝ) • D) ∧
      ∀ h ∈ H, |areaInv d (n:ℝ)*((crossings A h:ℝ)-volumeLoss ((n:ℝ) • D) h)| ≤ δ := by
  obtain ⟨n,hn,small⟩ := exists_small_scale D op bnd smooth K H hδ
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨t,ht,stable,good⟩ := exists_good_shift op bnd hp H small
    (BadCell.ae_stable D op bnd smooth hp)
  exact ⟨n,hn,t,sites bnd (n:ℝ) t,stable,good⟩

#print axioms exists_stable_good

end Lattice.BadGood
