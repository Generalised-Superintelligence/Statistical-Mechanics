module

public import Lattice.CoolRate

/-!
# Uniform entropy through zero temperature with a limiting boundary coefficient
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
open Lattice.Symbol (Occupation coeff hermitian)
open Lattice.FlowRelative (distance coeff_bound distance_nonneg)
open Lattice.CoolLimit (Match)
open Lattice.SampleRemainder (Warm)
open Lattice.CoolEndpoint (Endpoint)
open Continuum.GeometricExpansion (leading)
open Lattice.CoolVariance (profile Control atZero)
open Lattice.CoolRate (law)
namespace Lattice.CoolEntropy

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}
    {mg : Measurable g} {hα : 0 < α} {p n K : ℝ}
variable {x : Coordinates g}

/-- The exponent in the area-normalized error is common to the two terms
and to both observables, including the zero-temperature endpoint. -/
def Estimate (mg : Measurable g) (hα : 0 < α) (bd : Bornology.IsBounded D)
    (P : Prop) (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) (t₀ b : ℝ) :=
  ∃ δ C H : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ H ∧ ∀ T ∈ Icc (0:ℝ) t₀, ∀ L : ℝ, 1 ≤ L →
    ∀ Q, Observable (valid mg 0 T) hα Q →
    Error bd P Q L (law D x τ α b L T) (C*(1/L^δ+T^δ)) ∧
    ∀ θ ∈ unitCell, |areaInv d L*Q (sites bd L θ)-law D x τ α b L T| ≤ H

theorem join (geo : CropGeometry.Regular D bd) (u : 0 < t₀)
    (w : SampleWarm.Estimate mg hα bd P x τ t₀)
    (v : Control bd P x τ t₀) (z : Endpoint mg α bd P (difference τ g α) t₀ b) :
    Estimate mg hα bd P x τ t₀ b := by
  obtain ⟨η,C,_,hη,hC,_,warm⟩ := w
  obtain ⟨β,J,hβ,hJ,zero⟩ := CoolRate.cold geo.op z v hα
  obtain ⟨ρ,B,hρ,hB,k⟩ := z.2.1
  obtain ⟨K,hK,j⟩ := v.thermal
  obtain ⟨N,hN,o⟩ := SampleOscillation.bound geo
  let δ := min (min η β) (min ρ (1/4))
  have d₁ : δ ≤ η := (min_le_left ..).trans (min_le_left ..)
  have d₂ : δ ≤ β := (min_le_left ..).trans (min_le_right ..)
  have d₃ : δ ≤ ρ := (min_le_right ..).trans (min_le_left ..)
  have d₄ : δ ≤ 1/4 := (min_le_right ..).trans (min_le_right ..)
  have hδ : 0 < δ := by unfold δ; positivity
  let M := max (max C J) (B*t₀^(ρ-δ)+|weight α| * K*t₀^(1/4-δ))
  have c : C ≤ M := (le_max_left ..).trans (le_max_left ..)
  have r : J ≤ M := (le_max_right ..).trans (le_max_left ..)
  have m := hC.trans c
  refine ⟨δ,M,N+M*(1+t₀^δ),hδ,m,by positivity,?_⟩
  intro T ht L hl Q ho
  have h : Error bd P Q L (law D x τ α b L T) (M*(1/L^δ+T^δ)) := by
    rcases ht.1.eq_or_lt with eq|pos
    · subst T
      rw [Real.zero_rpow hδ.ne',add_zero,← div_eq_mul_one_div]
      exact enlarge (zero L hl Q ho)
        ((shrink hl hJ d₂).trans (div_le_div_of_nonneg_right r (by positivity)))
    · have t := show T ∈ Ioc (0:ℝ) t₀ from ⟨pos,ht.2⟩
      exact CoolRate.both geo.op hl t (warm T t L hl Q ho).1 hC hB hK (k T t)
        (j L hl T t) d₁ d₃ d₄ c (le_max_right ..)
  refine ⟨h,fun θ hθ => (o ho L hl θ hθ _).trans (add_le_add le_rfl (h.average.trans ?_))⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (div_le_self zero_le_one (Real.one_le_rpow hl hδ.le))
    (Real.rpow_le_rpow ht.1 ht.2 hδ.le)) m

variable [Nonempty d]

theorem smooth (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (x : Coordinates g) (A : Partition U) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D)) (u : 0 < t₀) :
    ∃ b : ℝ, Tendsto (difference (Continuum.GraphArea.area A) g α) (𝓝[>] 0) (𝓝 b) ∧
      Estimate mg hα bd (Sections D) x (Continuum.GraphArea.area A) t₀ b := by
  obtain ⟨b,z⟩ := CoolEndpoint.smooth mg hg reg hα A op bd sm u
  exact ⟨b,z.1,join (CropGeometry.smooth op bd sm) u
    (SampleWarm.smooth mg hg reg hα x A op bd ne sm t₀)
    (CoolVariance.smooth x A op bd ne sm t₀) z⟩

theorem poly (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (x : Coordinates g) (A : CrossPoly.Cover (region D)) (op : IsOpen D)
    (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) (u : 0 < t₀) :
    ∃ b : ℝ, Tendsto (difference (CrossPoly.area A) g α) (𝓝[>] 0) (𝓝 b) ∧
      Estimate mg hα bd True x (CrossPoly.area A) t₀ b := by
  obtain ⟨b,z⟩ := CoolEndpoint.poly mg hg reg hα A op bd ro u
  exact ⟨b,z.1,join (CropGeometry.poly op bd A ro).1 u
    (SampleWarm.poly mg hg reg hα x A op bd ne ro t₀)
    (CoolVariance.poly x A op bd ne ro t₀) z⟩

#print axioms smooth
#print axioms poly

end Lattice.CoolEntropy
