module

public import Lattice.PlaneCut
public import Lattice.ActiveTube
public import Lattice.WindowMean

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample

namespace Lattice.PlaneCut

variable {d : Type*} [Fintype d]

/-- The geometric conclusion in the form required for averaging window charges. -/
theorem eventually_planar {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (B : Finset (d → ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (z : d → ℤ) (θ : d → ℝ) (V : Finset (d → ℤ)),
      θ ∈ unitCell → CoversSwitches (D := D) L V →
      WindowMean.Planar (sites bnd L) B V z θ δ := by
  filter_upwards [eventually_good bnd smooth B hδ] with L hL
  intro z θ V hθ hV hswitch
  obtain ⟨φ,c,hcut,hsub,Bad,hmeas,hvol,hfin,hother⟩ := hL z θ V hθ hV hswitch
  exact ⟨φ,c,hcut,hsub,Bad,hmeas,hfin,hvol,hother⟩

/-- One may in particular use the exact finite unstable set from
`ActiveTube.common_exact`. -/
theorem eventually_planar_exact {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (B : Finset (d → ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (z : d → ℤ) (θ : d → ℝ) (V : Finset (d → ℤ)),
      θ ∈ unitCell → (∀ m, ActiveTube.unstable (L • D) m → m ∈ V) →
      WindowMean.Planar (sites bnd L) B V z θ δ := by
  filter_upwards [eventually_planar bnd smooth B hδ] with L hL
  intro z θ V hθ hV
  exact hL z θ V hθ (fun m u v hu hv hi ho => hV m ⟨u,v,hu,hv,hi,ho⟩)

#print axioms eventually_planar
#print axioms eventually_planar_exact

end Lattice.PlaneCut
