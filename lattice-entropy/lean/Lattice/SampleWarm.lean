module

public import Lattice.SampleVariance
public import Lattice.SampleOscillation

/-!
# Uniform two-term entropy estimates at positive temperature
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
open Lattice.SampleRemainder (residual Sections)
open Continuum.Directions (Sphere)
open Continuum.Dilation (loss)
open Continuum.FirstVariation (variation)
open scoped ENNReal
open Lattice.SampleDirection (difference prediction variance)
namespace Lattice.SampleWarm

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}

/-- The temperature interval has no lower cutoff depending on L. At each
temperature the same estimates hold for both choices of observable. -/
def Estimate (mg : Measurable g) (hα : 0 < α) (bd : Bornology.IsBounded D)
    (P : Prop) (a : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) (t₀ : ℝ) :=
  ∃ δ C H : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ H ∧ ∀ T ∈ Ioc (0:ℝ) t₀, ∀ L : ℝ, 1 ≤ L →
    ∀ Q, Observable (valid mg 0 T) hα Q →
    Error bd P Q L (prediction D a τ α L T) (C/L^δ) ∧
    ∀ θ ∈ unitCell, |areaInv d L*Q (sites bd L θ)-prediction D a τ α L T| ≤ H

theorem join {mg : Measurable g} {hα : 0 < α} {a : Coordinates g}
    (geo : CropGeometry.Regular D bd)
    (w : SampleRemainder.Warm mg 0 hα bd P (difference τ g α) t₀)
    (v : SampleVariance.Hot bd P a τ) : Estimate mg hα bd P a τ t₀ := by
  obtain ⟨δ,C,hδ,hC,est⟩ := w
  obtain ⟨β,B,hβ,hB,est'⟩ := v
  obtain ⟨M,hM,osc⟩ := SampleOscillation.bound geo
  let R := C+|weight α| * B
  have r : 0 ≤ R := by unfold R;positivity
  refine ⟨min δ β,R,M+R,lt_min hδ hβ,r,add_nonneg hM r,?_⟩
  intro T ht L hl Q o
  have u := compose (c:=weight α) (S:=Q) geo.op hl (est T ht L hl Q o)
    (est' T ht.1 L hl) (fun U => by unfold SampleRemainder.residual;ring)
  rw [SampleDirection.combined,← mul_div_assoc] at u
  have z := enlarge u (combine hl hC (mul_nonneg (abs_nonneg _) hB))
  refine ⟨z,fun θ hθ => (osc o L hl θ hθ _).trans (add_le_add le_rfl ?_)⟩
  exact z.average.trans (div_le_self r (Real.one_le_rpow hl (le_min hδ.le hβ.le)))

variable [Nonempty d]

/-- Mean absolute error for all smooth bounded open windows, pointwise
power error for uniformly bounded line sections, and a uniform constant
at the exceptional shifts of any smooth window. -/
theorem smooth (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (a : Coordinates g) (A : Partition U) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D)) (t₀ : ℝ) :
    Estimate mg hα bd (Sections D) a (Continuum.GraphArea.area A) t₀ :=
  join (CropGeometry.smooth op bd sm) (SampleRemainder.smooth mg hg reg hα A op bd sm t₀)
    (SampleVariance.smooth a A op bd ne sm)

/-- A regular open polyhedral window has the power error at every shift. -/
theorem poly (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (a : Coordinates g) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) (t₀ : ℝ) :
    Estimate mg hα bd True a (CrossPoly.area A) t₀ :=
  join (CropGeometry.poly op bd A ro).1 (SampleRemainder.poly mg hg reg hα A op bd ro t₀)
    (SampleVariance.poly a A op bd ne ro)

#print axioms smooth
#print axioms poly

end Lattice.SampleWarm
