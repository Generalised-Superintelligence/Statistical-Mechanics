module

public import Lattice.ColdLossWalk
public import Lattice.ConvexSample

/-!
# Exterior displacement counts over a sampled finite cut
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
open Lattice.Crystal Lattice.ConvexSample
namespace Lattice.WarmGainCount

variable {G ι : Type*} [AddCommGroup G]

def gained (A : Finset G) (z : ι → G) (l : List (Finset ι)) : Finset G :=
  ((ColdLoss.offsets z l).biUnion fun v => A.image (fun a => a-v)) \ A

def gainCount (A : Finset G) (z : ι → G) (l : List (Finset ι)) : ℝ :=
  (gained A z l).card

theorem mem_gained {A : Finset G} {z : ι → G} {l : List (Finset ι)} {x : G} :
    x ∈ gained A z l ↔ x ∉ A ∧ ∃ v ∈ ColdLoss.offsets z l, x+v ∈ A := by
  simp only [gained,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨⟨v,hv,a,ha,rfl⟩,hx⟩
    exact ⟨hx,v,hv,by simpa only [sub_add_cancel] using ha⟩
  · rintro ⟨hx,v,hv,h⟩
    exact ⟨⟨v,hv,x+v,h,add_sub_cancel_right x v⟩,hx⟩

theorem gainCount_nonneg (A : Finset G) (z : ι → G) (l : List (Finset ι)) :
    0 ≤ gainCount A z l := by unfold gainCount; positivity

variable {d : Type*} [Fintype d] {U : Set (d → ℝ)}

def avgGain (bnd : Bornology.IsBounded U) (L : ℝ)
    (z : ι → (d → ℤ)) (l : List (Finset ι)) : ℝ :=
  ∫ θ in unitCell, gainCount (sites bnd L θ) z l

end Lattice.WarmGainCount
#print axioms Lattice.WarmGainCount.mem_gained
