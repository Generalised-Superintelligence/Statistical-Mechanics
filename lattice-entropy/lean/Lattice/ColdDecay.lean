module

public import Lattice.ColdRank
public import Lattice.ColdCutoffEnvelope

/-!
# Entrywise bounds uniform over the sampling cell
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
open Lattice.Atoms (vec)
open Lattice.ColdRank (Envelope)
open Lattice.ColdCutoff (coefficient)
namespace Lattice.ColdDecay

variable {d : Type*} [Fintype d] {r q : ℝ}

def c (b : d → ℝ) (p : 0 < r) (t : d → ℝ) :=
  coefficient b p (WithLp.toLp 2 t)

omit [Fintype d] in
theorem within_cube {t : d → ℝ} (h : t ∈ unitCell) :
    ∀ i, (WithLp.toLp 2 t : EuclideanSpace ℝ d) i ∈ Set.Icc (-2:ℝ) 2 := by
  intro i
  obtain ⟨a,b⟩ := h i (Set.mem_univ i)
  change t i ∈ Set.Icc (-2:ℝ) 2
  exact ⟨by linarith,by linarith⟩

theorem uniform (b : d → ℝ) (p : 0 < r) (a : 0 < q) :
    ∃ w : (d → ℤ) → ℝ, Envelope w q ∧
      (∀ t ∈ unitCell, ∀ h, ‖c b p t h‖ ≤ w h) ∧
      (∀ t ∈ unitCell, ∀ u ∈ unitCell, ∀ h,
        ‖c b p t h - c b p u h‖ ≤ w h * ‖(WithLp.toLp 2 (t-u) : EuclideanSpace ℝ d)‖) := by
  obtain ⟨w,f,g,l,k⟩ := ColdCutoff.envelope b p a
  exact ⟨w,⟨f,g⟩,fun _ h m => l _ m (within_cube h),
    fun _ t _ u m => k _ _ m (within_cube t) (within_cube u)⟩

theorem ordinary {w : (d → ℤ) → ℝ} (a : Envelope w q) (p : 0 < q) (b : q ≤ 1) :
    Summable w := Continuum.RankSum.ordinary p b a.1 (ColdRank.moment a)

theorem summable (b : d → ℝ) (p : 0 < r) {t : d → ℝ} (a : t ∈ unitCell) :
    Summable fun h => ‖c b p t h‖ := by
  obtain ⟨w,f,g,_⟩ := uniform b p zero_lt_one
  exact (ordinary f zero_lt_one le_rfl).of_nonneg_of_le (fun _ => norm_nonneg _) (g t a)

#print axioms uniform

end Lattice.ColdDecay
