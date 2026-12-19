module

public import Lattice.CoolVariance

/-!
# A common size and temperature exponent for the two entropy observables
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
namespace Lattice.CoolRate

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}
    {mg : Measurable g} {hα : 0 < α} {p n K : ℝ}
variable {x : Coordinates g}

def law (D : Set (d → ℝ)) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (α b L T : ℝ) :=
  b + weight α * profile D x τ L T

theorem shift (hf : |difference τ g α T-b| ≤ B)
    (hv : |variance D x τ L T-profile D x τ L T| ≤ K) :
    |prediction D x τ α L T-law D x τ α b L T| ≤ B+|weight α| * K := by
  rw [← SampleDirection.combined,law,add_sub_add_comm,← mul_sub]
  exact (abs_add_le ..).trans (add_le_add hf (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)))

theorem cold (op : IsOpen D) (w : Endpoint mg α bd P (difference τ g α) t₀ b)
    (v : Control bd P x τ t₀) (hα : 0 < α) :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ Q, Observable (valid mg 0 0) hα Q →
      Error bd P Q L (law D x τ α b L 0) (C/L^β) := by
  obtain ⟨δ,C,hδ,hC,q₀⟩ := w.2.2
  obtain ⟨η,B,hη,hB,v₀⟩ := v.cold
  refine ⟨min δ η,C+|weight α| * B,lt_min hδ hη,by positivity,?_⟩
  intro L hl Q ho
  have eq (A : Finset (Grid d)) :
      Q A = q mg 0 α 0 A + weight α * Surface.excess (occupation g 0 0) A := by
    rw [CoolTrace.zero (mg:=mg) ho,q,sub_add_cancel]
  have j := compose op hl (q₀ L hl) (v₀ L hl) eq
  rw [← mul_div_assoc] at j
  rw [law,profile,ite_eq_left rfl]
  exact enlarge j (combine hl hC (mul_nonneg (abs_nonneg _) hB))

theorem lower {ρ : ℝ} (t : T ∈ Ioc (0:ℝ) t₀) (h : δ ≤ ρ) :
    T^ρ ≤ t₀^(ρ-δ)*T^δ := by
  have p := t.1
  calc
    _ = T^(ρ-δ)*T^δ := by rw [← Real.rpow_add p,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow p.le t.2 (sub_nonneg.mpr h))
      (by positivity)

theorem both {ρ : ℝ} (op : IsOpen D) (p : 1 ≤ L) (t : T ∈ Ioc (0:ℝ) t₀)
    (h : Error bd P Q L (prediction D x τ α L T) (C/L^η))
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hf : |difference τ g α T-b| ≤ B*T^ρ)
    (hv : |variance D x τ L T-profile D x τ L T| ≤ K*T^(1/4:ℝ))
    (u : δ ≤ η) (y : δ ≤ ρ) (z : δ ≤ 1/4) {M : ℝ}
    (a : C ≤ M) (b' : B*t₀^(ρ-δ)+|weight α| * K*t₀^(1/4-δ) ≤ M) :
    Error bd P Q L (law D x τ α b L T) (M*(1/L^δ+T^δ)) := by
  apply enlarge (center op p h (shift hf hv))
  rw [mul_add,← div_eq_mul_one_div]
  refine add_le_add ((shrink p hc u).trans (div_le_div_of_nonneg_right a (by positivity))) ?_
  have e := mul_le_mul_of_nonneg_left (lower t y) hb
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lower t z) hk)
    (abs_nonneg (weight α))
  have w := mul_le_mul_of_nonneg_right b' (Real.rpow_nonneg t.1.le δ)
  exact (add_le_add e k).trans ((le_of_eq (by ring)).trans w)

#print axioms cold
#print axioms both

end Lattice.CoolRate
