module

public import Lattice.SampleEstimate
public import Lattice.EntropySampling

/-!
# A common positive-temperature power estimate for the two entropy remainders
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid)
open Lattice.CropDrift (avgError mean abs_integrable constants)
open Lattice.Cooling (occupation valid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.SampleEstimate
open Lattice.EntropySampling (Observable)
open Lattice.CropRemainder (q m)
open Lattice.SlabResponse (Regular)
namespace Lattice.SampleRemainder

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}

def Sections (D : Set (d → ℝ)) := ∃ N, PatternSection.SectionBound D N

def residual (a : UnitAddTorus d → ℝ) (α : ℝ) (Q : Finset (Grid d) → ℝ) :=
  fun S => Q S - weight α * Surface.excess a S

def Warm (me : Measurable e) (μ : ℝ) (hα : 0 < α) (bd : Bornology.IsBounded D)
    (P : Prop) (f : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ T ∈ Ioc (0:ℝ) t₀, ∀ L : ℝ, 1 ≤ L →
    ∀ Q, Observable (valid me μ T) hα Q →
    Error bd P (residual (occupation e μ T) α Q) L (f T) (C/L^δ)

theorem warm (me : Measurable e) (he : ContDiff ℝ ∞ (lift e)) (reg : Regular e μ)
    (hα : 0 < α) (geom : CropGeometry.Regular D bd) (tubes : SlabThin.Uniform (region D))
    (short : P → CropGeometry.Short bd β) (hp : 0 < β) (hs : β ≤ 1/4)
    (lim : FlowFamily.Limits me μ hα bd f) (t₀ : ℝ) : Warm me μ hα bd P f t₀ := by
  have u := SlabResponse.bounds me he reg bd tubes t₀
  obtain ⟨δ,C,hδ,hC,s⟩ := FlowFamily.average me he hα geom lim u
  by_cases z : P
  · obtain ⟨η,B,hη,hB,t⟩ := FlowFamily.sample me he hα geom (short z) hp hs lim u
    refine ⟨min δ η,C+B,lt_min hδ hη,by positivity,?_⟩
    intro T ht L hl Q o
    obtain ⟨a,b⟩ := s T ht L hl
    have k := combine (δ:=δ) (β:=η) hl hC hB
    have c : C/L^δ ≤ (C+B)/L^(min δ η) :=
      (le_add_of_nonneg_right (by positivity)).trans k
    have d' : B/L^η ≤ (C+B)/L^(min δ η) :=
      (le_add_of_nonneg_left (by positivity)).trans k
    rcases o with rfl | rfl
    · exact ⟨a.1.trans c,fun _ θ hθ => (t T ht L hl θ hθ).1.trans d'⟩
    · exact ⟨b.1.trans c,fun _ θ hθ => (t T ht L hl θ hθ).2.trans d'⟩
  · refine ⟨δ,C,hδ,hC,?_⟩
    intro T ht L hl Q o
    obtain ⟨a,b⟩ := s T ht L hl
    rcases o with rfl | rfl
    · exact ⟨a.1,fun h => (z h).elim⟩
    · exact ⟨b.1,fun h => (z h).elim⟩

theorem smooth [Nonempty d] (me : Measurable e) (he : ContDiff ℝ ∞ (lift e))
    (reg : Regular e μ) (hα : 0 < α) (A : Partition U) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (sm : Smooth (region D)) (t₀ : ℝ) :
    Warm me μ hα bd (Sections D) (fun T => CropRemainder.coefficient e μ α T A) t₀ := by
  apply warm me he reg hα (CropGeometry.smooth op bd sm) (SlabThin.smooth bd sm)
    (β:=1/4) _ (by norm_num) le_rfl (FlowFamily.smooth_limits me he hα op sm A)
  rintro ⟨N,h⟩
  exact CropGeometry.smooth_short op bd sm h

theorem poly (me : Measurable e) (he : ContDiff ℝ ∞ (lift e)) (reg : Regular e μ)
    (hα : 0 < α) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ro : interior (closure (region D)) = region D) (t₀ : ℝ) :
    Warm me μ hα bd True (fun T => CropRemainderPoly.coefficient e μ α T A) t₀ := by
  obtain ⟨geom,short⟩ := CropGeometry.poly op bd A ro
  have flat : SamplingPoly.FlatBoundary (region D) := ⟨A.F,A.unit,fun x hx => A.contains x hx⟩
  exact warm me he reg hα geom (SlabThin.flat flat) (fun _ => short) (by norm_num)
    (by norm_num) (FlowFamily.poly_limits me he hα op A ro) t₀

#print axioms smooth
#print axioms poly

end Lattice.SampleRemainder
