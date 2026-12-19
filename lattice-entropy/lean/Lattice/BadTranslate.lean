module

public import Lattice.Atoms
public import Continuum.GraphWindow

/-!
# Moving a sampling phase into the spatial region

Translations preserve the geometric hypotheses, including the local
smooth graph description at boundary points.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Pointwise Classical ENat
open Continuum.GraphWindow (Graph Smooth)
namespace Lattice.BadTranslate

def shift {d : Type*} (D : Set (d → ℝ)) (c : d → ℝ) : Set (d → ℝ) :=
  {x | x+c∈D}

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

omit [Fintype d] in
theorem open_shift (hD : IsOpen D) (c : d → ℝ) : IsOpen (shift D c) :=
  hD.preimage (continuous_id.add continuous_const)

theorem bounded_shift (hD : Bornology.IsBounded D) (c : d → ℝ) : Bornology.IsBounded (shift D c) :=
  (isometry_add_right c).antilipschitzWith.isBounded_preimage hD

omit [Fintype d] in
theorem connected_shift (hD : IsConnected D) (c : d → ℝ) : IsConnected (shift D c) :=
  (Homeomorph.addRight c).isConnected_preimage.mpr hD

omit [Fintype d] in
theorem nonempty_shift (hD : D.Nonempty) (c : d → ℝ) : (shift D c).Nonempty := by
  obtain ⟨x,hx⟩ := hD
  exact ⟨x-c,by change x-c+c∈D; simpa using hx⟩

section Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def graphShift (G : Graph E) (v : E) : Graph E where
  e := G.e
  unit := G.unit
  g := fun y => G.g (y+v)
  continuous := G.continuous.comp (continuous_id.add continuous_const)
  height := by
    intro y s
    rw [show y+s • G.e+v = (y+v)+s • G.e by abel,G.height]

theorem graph_shift {U : Set E} (v : E) {n : WithTop ℕ∞}
    (h : ∀ x∈frontier U, ∃ G : Graph E, ContDiffAt ℝ n G.g x ∧
      ∀ᶠ y in 𝓝 x, (y∈U ↔ G.g y<0)) :
    ∀ x∈frontier ((fun y : E => y+v) ⁻¹' U), ∃ G : Graph E, ContDiffAt ℝ n G.g x ∧
      ∀ᶠ y in 𝓝 x, (y∈((fun z : E => z+v) ⁻¹' U) ↔ G.g y<0) := by
  intro x hx
  have hfrontier : (fun y : E => y+v) ⁻¹' frontier U = frontier ((fun y : E => y+v) ⁻¹' U) :=
    (Homeomorph.addRight v).preimage_frontier U
  have hx' : x+v ∈ frontier U := by
    rw [← hfrontier] at hx
    exact hx
  obtain ⟨G,hG,hside⟩ := h (x+v) hx'
  have hd : ContDiffAt ℝ n (fun y : E => y+v) x := by fun_prop
  refine ⟨graphShift G v,?_,?_⟩
  · change ContDiffAt ℝ n (G.g ∘ fun y : E => y+v) x
    exact hG.comp x hd
  have ht : Tendsto (fun y : E => y+v) (𝓝 x) (𝓝 (x+v)) :=
    (continuous_id.add continuous_const).continuousAt.tendsto
  exact ht.eventually hside

end Graph

omit [Fintype d] in
theorem region_shift (D : Set (d → ℝ)) (c : d → ℝ) : Atoms.region (shift D c) =
    (fun x : EuclideanSpace ℝ d => x+WithLp.toLp 2 c) ⁻¹' Atoms.region D := by
  ext x
  rfl

theorem smooth_shift (hD : Smooth (Atoms.region D)) (c : d → ℝ) : Smooth (Atoms.region (shift D c)) := by
  rw [region_shift]
  exact graph_shift (WithLp.toLp 2 c) hD

theorem smoothInf_shift (hD : ∀ x∈frontier (Atoms.region D), ∃ G : Graph (EuclideanSpace ℝ d),
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) G.g x ∧ ∀ᶠ y in 𝓝 x, (y∈Atoms.region D ↔ G.g y<0)) (c : d → ℝ) :
    ∀ x∈frontier (Atoms.region (shift D c)), ∃ G : Graph (EuclideanSpace ℝ d),
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) G.g x ∧ ∀ᶠ y in 𝓝 x, (y∈Atoms.region (shift D c) ↔ G.g y<0) := by
  rw [region_shift]
  exact graph_shift (WithLp.toLp 2 c) hD

omit [Fintype d] in
theorem scale_shift (D : Set (d → ℝ)) (L : ℝ) (c : d → ℝ) :
    L • shift D c = shift (L • D) (L • c) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change L • y+L • c∈L • D
    exact ⟨y+c,hy,smul_add _ _ _⟩
  · intro hx
    change x+L • c∈L • D at hx
    obtain ⟨y,hy,he⟩ := hx
    refine ⟨y-c,?_,?_⟩
    · change y-c+c ∈ D
      simpa using hy
    · change L • y = x+L • c at he
      change L • (y-c) = x
      rw [smul_sub,he,add_sub_cancel_right]

end Lattice.BadTranslate
