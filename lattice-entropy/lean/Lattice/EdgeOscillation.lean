module

public import Lattice.EdgeFormula

/-!
# Variance observables and the bound at exceptional shifts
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
open Lattice.CropRemainder (q m)
open Lattice.SlabResponse (Regular)
open Lattice.SampleRemainder (residual Sections)
open Continuum.Directions (Sphere)
open Continuum.Dilation (loss)
open Continuum.FirstVariation (variation)
open scoped ENNReal
open Lattice.SampleDirection (difference prediction variance)
open Lattice.Symbol (Occupation coeff hermitian)
open Lattice.FlowRelative (distance coeff_bound distance_nonneg)
open Lattice.CoolLimit (Match)
open Lattice.SampleRemainder (Warm)
open Lattice.CoolEndpoint (Endpoint)
open Continuum.GeometricExpansion (leading)
open Lattice.CoolVariance (profile Control atZero)
open Lattice.CoolRate (law)
open Continuum.Directions (width)
open Lattice.Atoms (vec)
open Lattice.SamplingFloor (error)
open Lattice.Symbol (filled)
open Lattice.ColdVariance (halfArea)
open Lattice.CoolSequence (defect)
open Lattice.PulseConstant (constant correction)
open Lattice.CoolLaw (Limits)
open Lattice.LevelCold (normals)
open Lattice.EdgeFormula (cold)
open Lattice.PulseLaw (excess)
namespace Lattice.EdgeOscillation

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}
    {mg : Measurable g} {hα : 0 < α} {p n K : ℝ}
variable {x : Coordinates g}
variable {sizes temps : ℕ → ℝ} {origins : ℕ → (d → ℝ)}
  {obs : ℕ → Finset (Grid d) → ℝ}

def Observable {s : UnitAddTorus d → ℝ} (h : Occupation s) (Q : Finset (Grid d) → ℝ) :=
  Q = SiteTrace.excess h LayerTransfer.variance ∨ Q = OuterVariance.qM h

theorem eq {h : Occupation s} (o : Observable h Q) : Q = Surface.excess s := by
  rcases o with rfl|rfl
  · exact funext (SiteTrace.excess_variance h)
  · exact funext (OuterVariance.qM_eq h)

def price := ∫ t in Ioc (0:ℝ) 1, |1-2*t|

theorem price_nonneg : 0 ≤ price := TraceLimit.variation_nonneg (fun t => 1-2*t)

theorem lipschitz (h : Occupation s) (X Y : Finset (Grid d)) :
    |Surface.excess s X-Surface.excess s Y| ≤ Pattern.distance X Y * price := by
  have k : (((X \ Y) ∪ (Y \ X)).card:ℝ) ≤ Pattern.distance X Y := by
    rw [CropGeometry.distance_eq]
    exact_mod_cast Finset.card_union_le _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k price_nonneg)
  rw [← OuterVariance.qM_eq h,← OuterVariance.qM_eq h]
  exact (OuterTrace.qM_rule (OuterVariance.varianceRule h)).lipschitz
    (SampleOscillation.changes X Y)

theorem bound (geo : CropGeometry.Regular D bd) :
    ∃ M ≥ 0, ∀ {s : UnitAddTorus d → ℝ}, Occupation s →
      ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ z : ℝ,
        |areaInv d L*Surface.excess s (sites bd L θ)-z| ≤ M + avgError bd (Surface.excess s) L z := by
  obtain ⟨J,j⟩ := geo.changes
  let M := |J| * price
  refine ⟨M,mul_nonneg (abs_nonneg _) price_nonneg,?_⟩
  intro s h L hl θ hθ z
  have a : 0 ≤ areaInv d L := by unfold areaInv;positivity
  let Q := Surface.excess s
  have k (φ : d → ℝ) (hφ : φ ∈ unitCell) :
      |areaInv d L*Q (sites bd L θ)-areaInv d L*Q (sites bd L φ)| ≤ M := by
    rw [← mul_sub,abs_mul,abs_of_nonneg a]
    refine (mul_le_mul_of_nonneg_left (lipschitz h _ _) a).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((j L hl θ hθ φ hφ).trans (le_abs_self _)) price_nonneg
  have u := constants d M
  have v := abs_integrable geo.op bd hl Q z
  refine (ShiftTrace.cell_const (d:=d) |areaInv d L*Q (sites bd L θ)-z|).symm.le.trans ?_
  refine (setIntegral_mono_on (constants d _) (u.add v) ShiftTrace.cell_measurable ?_).trans_eq ?_
  · intro φ hφ
    exact (abs_sub_le _ (areaInv d L*Q (sites bd L φ)) _).trans (add_le_add (k φ hφ) le_rfl)
  · simp only [Pi.add_apply]
    rw [integral_add u v,ShiftTrace.cell_const]
    rfl

end Lattice.EdgeOscillation
