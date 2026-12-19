module

public import Lattice.SampleRemainder

/-!
# A bounded error at every shift from the absolute shift average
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
namespace Lattice.SampleOscillation

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}

theorem changes (X Y : Finset (Grid d)) :
    SiteChange.changes X Y ((X \ Y) ∪ (Y \ X)) := by
  intro i hi
  simp only [Finset.mem_union,Finset.mem_sdiff] at hi
  tauto

theorem lipschitz {s : UnitAddTorus d → ℝ} {h : Symbol.Occupation s} {hα : 0 < α}
    (o : Observable h hα Q) (X Y : Finset (Grid d)) :
    |Q X-Q Y| ≤ Pattern.distance X Y * (2*Real.log 2) := by
  have k : (((X \ Y) ∪ (Y \ X)).card:ℝ) ≤ Pattern.distance X Y := by
    rw [CropGeometry.distance_eq]
    exact_mod_cast Finset.card_union_le _ _
  have b : 0 ≤ 2*Real.log 2 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k b)
  rcases o with rfl|rfl
  · have v := (TraceLimit.entropy_excess_rule h hα).lipschitz (changes X Y)
    rwa [TraceLimit.entropy_excess_rule_cap] at v
  · have v := (OuterTrace.entropyM_rule h hα).lipschitz (changes X Y)
    rwa [OuterTrace.entropyM_rule_cap] at v

theorem bound (geo : CropGeometry.Regular D bd) :
    ∃ M ≥ 0, ∀ {s : UnitAddTorus d → ℝ} {h : Symbol.Occupation s} {α : ℝ} {hα : 0 < α}
      {Q : Finset (Grid d) → ℝ}, Observable h hα Q →
      ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ z : ℝ,
        |areaInv d L*Q (sites bd L θ)-z| ≤ M + avgError bd Q L z := by
  obtain ⟨J,j⟩ := geo.changes
  let M := |J| * (2*Real.log 2)
  refine ⟨M,by unfold M;positivity,?_⟩
  intro s h α hα Q o L hl θ hθ z
  have a : 0 ≤ areaInv d L := by unfold areaInv;positivity
  have k (φ : d → ℝ) (hφ : φ ∈ unitCell) :
      |areaInv d L*Q (sites bd L θ)-areaInv d L*Q (sites bd L φ)| ≤ M := by
    rw [← mul_sub,abs_mul,abs_of_nonneg a]
    refine (mul_le_mul_of_nonneg_left (lipschitz o _ _) a).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((j L hl θ hθ φ hφ).trans (le_abs_self _)) (by positivity)
  have u := constants d M
  have v := abs_integrable geo.op bd hl Q z
  refine (ShiftTrace.cell_const (d:=d) |areaInv d L*Q (sites bd L θ)-z|).symm.le.trans ?_
  refine (setIntegral_mono_on (constants d _) (u.add v) ShiftTrace.cell_measurable ?_).trans_eq ?_
  · intro φ hφ
    exact (abs_sub_le _ (areaInv d L*Q (sites bd L φ)) _).trans (add_le_add (k φ hφ) le_rfl)
  · simp only [Pi.add_apply]
    rw [integral_add u v,ShiftTrace.cell_const]
    rfl

#print axioms bound

end Lattice.SampleOscillation
