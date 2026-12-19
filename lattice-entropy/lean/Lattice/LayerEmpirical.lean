module

public import Lattice.LayerMove

/-!
# Recovering the layer measure from the actual lattice samples
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.LocalRule (view)
open Lattice.RootBits Lattice.RootMix Lattice.RootMark Lattice.RootLayer
open Lattice.RootNormal (height)
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
namespace Lattice.LayerEmpirical

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}

/-- Rescale the empirical counts of the sites that can change under a
bounded displacement. Restrict their weak limit to the partially filled
tangent layers. Restricting before the limit would discard exact ties. -/
def FromSamples (bd : Bornology.IsBounded D) (L : ℕ → ℝ)
    (θ : ℕ → d → ℝ) (N : RootNormal.Field D) (σ : Measure (Layer d)) :=
  ∃ (V : ℕ → Finset (d → ℤ)) (ρ : Measure (Layer d)),
    (∀ i m, m ∈ V i ↔ ActiveTube.unstable (L i • D) m) ∧
    IsFiniteMeasure ρ ∧ σ = ρ.restrict (valid N) ∧
    ∀ g : Layer d → ℝ, Continuous g →
      Tendsto (fun i => areaInv d (L i) * ∑ m ∈ V i,
        g ((L i)⁻¹ • latticeCast m,encode (view m (sites bd (L i) (θ i)))))
        atTop (𝓝 (∫ z, g z ∂ρ))

theorem identify (l : Limit a p ν C) (N : RootNormal.Field D) :
    FromSamples bnd (fun i => (a i).L) (fun i => (a i).θ) N (RootIntegral.sigma ν p N) := by
  let ρ := (ν : Measure (State X d)).map (proj p)
  have cp : Continuous (proj (d := d) p) :=
    (l.iso.continuous.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  refine ⟨fun i => (a i).V,ρ,fun i => (a i).exactV,inferInstance,rfl,?_⟩
  intro g c
  have u := RootCompact.weak l.weak (c.comp cp)
  unfold ρ
  rw [integral_map cp.measurable.aemeasurable c.aestronglyMeasurable]
  refine u.congr ?_
  intro i
  rw [integrate (a i) l.op (c.comp cp)]
  congr 1
  have e (v : d → ℝ) :
      ∑ m ∈ (a i).V, (g ∘ proj p) (atom (a i) m v) =
        ∑ m ∈ (a i).V, g ((a i).L⁻¹ • latticeCast m,
          encode (view m (sites bnd (a i).L (a i).θ))) := by
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Function.comp_apply,proj,atom,l.base_eq i m hm]
  simp_rw [e]
  rw [integral_const,probReal_univ,one_smul]

#print axioms identify

end Lattice.LayerEmpirical
