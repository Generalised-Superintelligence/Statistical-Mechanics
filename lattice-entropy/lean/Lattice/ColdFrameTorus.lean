module

public import Lattice.ColdFrame

/-!
# Embedded sampled operators on the full torus Hilbert space
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace Pointwise Classical
open Lattice.Crystal Lattice.ConvexSample Lattice.Symbol
open Continuum.OrthogonalJoin (embed)
namespace Lattice.ColdFrame

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι]

/-- Conjugating a frame by a bounded map is the frame of the image vectors. -/
theorem embed_frame (T : H →L[ℂ] K) (w : ι → H) :
    embed T (frame w) = frame (fun i => T (w i)) := by
  ext z : 1
  simp only [embed,comp_apply,frame,sum_apply,rankOne_apply,map_sum,map_smul,adjoint_inner_right]

variable {d : Type*} [Fintype d] {Γ : Set (d → ℝ)} {b : d → ℝ}

def torusWave (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (x : d → ℝ) : LatticeFourier.Torus d :=
  torusMap m bd sub (wave (window m bd) x)

theorem torusWave_ae (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (x : d → ℝ) :
    torusWave m bd sub x =ᵐ[volume]
      (fun t => (filled (Wrapped.block b Γ) t : ℂ) * phaseAt x (WithLp.toLp 2 (Wrapped.lift b t))) := by
  refine (torusMap_wave m bd sub x).trans (ae_of_all _ fun t => ?_)
  by_cases h : t ∈ Wrapped.block b Γ
  · simp [filled,h]
  · simp [filled,h]

def torusR (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (A : Finset (d → ℤ)) (θ : d → ℝ) :
    LatticeFourier.Torus d →L[ℂ] LatticeFourier.Torus d :=
  frame (fun i : A => torusWave m bd sub (latticeCast i.val+θ))

theorem torusR_embed (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (A : Finset (d → ℤ)) (θ : d → ℝ) :
    torusR m bd sub A θ = embed (torusMap m bd sub) (R (window m bd) A θ) :=
  (embed_frame (torusMap m bd sub) _).symm

theorem torusR_represents (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (A : Finset (d → ℤ)) (θ : d → ℝ) :
    Continuum.CutTrace.Represents (torusR m bd sub A θ)
      (fun f => SiteTrace.trace (sea (Wrapped.measurable b m)) f A) := by
  rw [torusR_embed]
  exact Continuum.CutTrace.isometry _ (torusMap_inner m bd sub) (represents m bd sub A θ)

variable {D : Set (d → ℝ)}

theorem torus_average (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (sub : Γ ⊆ Wrapped.cell b) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (L : ℝ) (p : 0 < L) (f g : LatticeFourier.Torus d) :
    (∫ θ in unitCell, ⟪f,torusR m bd sub (sites bnd L θ) θ g⟫_ℂ) =
      ⟪f,embed (torusMap m bd sub)
        (Continuum.Band.kernel (window m bd) (spatial op bnd L p)) g⟫_ℂ := by
  have h (A : Continuum.Band.Dom (window m bd) →L[ℂ] Continuum.Band.Dom (window m bd)) :
      ⟪f,embed (torusMap m bd sub) A g⟫_ℂ =
        ⟪adjoint (torusMap m bd sub) f,A (adjoint (torusMap m bd sub) g)⟫_ℂ := by
    simp only [embed,comp_apply]
    rw [adjoint_inner_left]
  simp_rw [torusR_embed,h]
  exact continuum_average (window m bd) op bnd L p _ _

end Lattice.ColdFrame
#print axioms Lattice.ColdFrame.torusR_represents
#print axioms Lattice.ColdFrame.torus_average
