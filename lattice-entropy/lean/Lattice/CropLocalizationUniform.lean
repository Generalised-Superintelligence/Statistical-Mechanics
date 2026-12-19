module

public import Lattice.CropLocalization
public import Lattice.CropCurvature

/-! Uniform power saving for geometrically sampled lattice regions. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.CropBox
namespace Lattice.CropLocalization

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}

theorem uniform (geom : CropTube.Uniform D bd) {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (q : Finset (Grid d) → ℝ), q ∅=0 → Invariant q →
      Subextensive q → CropCurvature.Controls bd q η K →
      ∀ L : ℝ, 1≤L → ∀ θ ∈ unitCell, ∀ r : ℕ, 1≤r →
        |areaInv d L*(q (sites bd L θ)-estimate q (sites bd L θ) r)| ≤ C'/(r:ℝ)^η := by
  obtain ⟨C,hC,H⟩ := CropCurvature.curvature geom hη hK
  have hp : 0 < 1-(2:ℝ)^(-η) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη))
  refine ⟨(4:ℝ)^Fintype.card d*C/(1-(2:ℝ)^(-η)),by positivity,?_⟩
  intro q q0 inv sub control L hL θ hθ r hr
  exact bound q0 inv sub (sites bd L θ) (areaInv d L) hη
    (H q q0 inv control L hL θ hθ) r hr

#print axioms uniform

end Lattice.CropLocalization
