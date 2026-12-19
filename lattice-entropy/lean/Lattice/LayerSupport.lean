module

public import Lattice.LayerAxis
public import Lattice.LayerPair

/-!
# Only rational normal directions of positive surface area carry a correction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ENNReal
open Lattice.RootBits Lattice.RootMix Lattice.RootMark Lattice.RootLayer
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.Crystal Lattice.ConvexSample Lattice.RootNormal
open Lattice.RootIdentity (Split)
open Lattice.LayerMove (move live)
open Lattice.RootIntegral (sigma)
open Lattice.Atoms (vec region)
open Lattice.RootTypical (typical)
open Lattice.TangentPath (turn)
open Lattice.TangentAverage (reversal)
open Lattice.ColdVariance (halfArea)
open Lattice.LayerSlice (Directions plane response narrow)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open scoped RealInnerProductSpace
open Lattice.LayerAxis (axis represents)
open Lattice.LayerOrthogonal (misses)
open Continuum.GraphArea (area)
namespace Lattice.LayerSupport

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ} {f : RootNormal.Field D}
variable {U : Finset (Patch (region D))} {F : Finset (d → ℤ)}

theorem transfer (A : Partition U) (sm : Smooth (region D))
    (l : Limit a p ν C) (f : RootNormal.Field D) (test : misses (halfArea A) F) :
    ∀ᵐ z ∂sigma ν p f, ¬ ∀ h ∈ F, height (f.normal z.1) h = 0 := by
  have m : MeasurableSet {z : Layer d | ∀ h ∈ F, height (f.normal z.1) h = 0} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (height_meas (f.measurable.comp measurable_fst) h) measurable_const
  apply ae_restrict_of_ae
  apply (ae_map_iff (proj_meas l.iso.continuous.measurable).aemeasurable m.compl).mpr
  exact LayerOrthogonal.transfer A sm l f test

def Rational (f : RootNormal.Field D) (τ : Measure (Directions d)) (z : Layer d) :=
  ∃ b : d → ℤ, b ≠ 0 ∧ represents (f.normal z.1) b ∧ 0 < τ (axis b)

/-- The cyclic group condition gives a countable set of candidate axes.
The joint tangency test discards every axis of zero surface area. -/
theorem supported (A : Partition U) (sm : Smooth (region D))
    (l : Limit a p ν C) (f : RootNormal.Field D) :
    ∀ᵐ z ∂sigma ν p f, Rational f (area A) z := by
  have all (b : d → ℤ) : ∀ᵐ z ∂sigma ν p f, b ≠ 0 → represents (f.normal z.1) b →
      0 < area A (axis b) := by
    by_cases y : 0 < area A (axis b)
    · exact ae_of_all _ fun _ _ _ => y
    by_cases x : b = 0
    · exact ae_of_all _ fun _ ne => (ne x).elim
    have w : halfArea A (axis b) = 0 :=
      Measure.smul_absolutelyContinuous (nonpos_iff_eq_zero.mp (not_lt.mp y))
    obtain ⟨B,u,v⟩ := LayerAxis.test x w
    exact (transfer A sm l f u).mono fun _ t _ r => (t (v _ r)).elim
  filter_upwards [ae_all_iff.mpr all,LayerHeights.cyclic l f,RootIntegral.supported ν p f]
    with z good cyclic hz
  obtain ⟨b,ne,hb⟩ := LayerAxis.integer (f.regular _ hz.1).1 cyclic
  exact ⟨b,ne,hb,good b ne hb⟩

theorem localized (A : Partition U) (sm : Smooth (region D))
    (l : Limit a p ν C) (f : RootNormal.Field D)
    (h : d → ℤ) (miss : ∀ b : d → ℤ, b ≠ 0 → 0 < area A (axis b) →
      ⟪vec b,vec h⟫ ≠ 0) : LayerPair.rate f (sigma ν p f) h = 0 := by
  have e : sigma ν p f (LayerStationary.tie f h) = 0 := by
    apply measure_mono_null _ (ae_iff.mp (supported A sm l f))
    intro z hz
    rintro ⟨b,ne,⟨c,pc,eq⟩,pos⟩
    change height (f.normal z.1) h = 0 at hz
    exact mul_ne_zero pc (miss b ne pos) ((eq h).symm.trans hz)
  rw [LayerPair.rate,Measure.restrict_eq_zero.mpr e]
  simp

#print axioms supported
#print axioms localized

end Lattice.LayerSupport
