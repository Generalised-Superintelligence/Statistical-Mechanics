module

public import Lattice.EdgeOscillation

/-!
# A common statement for the two sampling estimates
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
namespace Lattice.EdgeSampling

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

def warm (D : Set (d → ℝ)) (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d)))
    (f : ℝ → ℝ) (L T : ℝ) :=
  SampleDirection.boundary τ g f T +
    Real.pi^2 * EdgeFormula.b f * SampleDirection.correction D x L T

theorem warm_entropy (x : Coordinates g) (hα : 0 < α) :
    warm D x τ (entropy α) L T = prediction D x τ α L T := by
  rw [warm,EdgeFormula.b,Pulse.ends hα,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem warm_variance (x : Coordinates g) :
    warm D x τ LayerTransfer.variance L T = variance D x τ L T := by
  rw [warm,EdgeFormula.variance_b,mul_div_cancel₀ _ (by positivity),one_mul]
  rfl

/-- The functions Q are allowed to vary with temperature, size and shift
when applying the pointwise bounds.  A single choice is used inside each
shift average. -/
def Estimate (bd : Bornology.IsBounded D) (P : Prop) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (t₀ : ℝ) (f : ℝ → ℝ)
    (I : ℝ → (Finset (Grid d) → ℝ) → Prop) :=
  ∃ ε C H : ℝ, 0 < ε ∧ 0 ≤ C ∧ 0 ≤ H ∧ ∀ L : ℝ, 1 ≤ L →
    ∀ T ∈ Icc (0:ℝ) t₀, ∀ Q, I T Q →
      (0 < T → Error bd P Q L (warm D x τ f L T) (C/L^ε) ∧
        ∀ θ ∈ unitCell, |areaInv d L*Q (sites bd L θ)-warm D x τ f L T| ≤ H) ∧
      Error bd P Q L (cold D x τ f L T) (C*(1/L^ε+T^ε)) ∧
        ∀ θ ∈ unitCell, |areaInv d L*Q (sites bd L θ)-cold D x τ f L T| ≤ H

theorem resize (p : 1 ≤ L) (ht : T ∈ Icc (0:ℝ) t₀) (z : 0 < δ)
    (h : Error bd P Q L a (C*(1/L^β+T^β))) (c : 0 ≤ C) (v : δ ≤ β) (b : C ≤ B)
    (i : C*t₀^(β-δ) ≤ B) : Error bd P Q L a (B*(1/L^δ+T^δ)) := by
  refine enlarge h ?_
  rw [mul_add,mul_add,← div_eq_mul_one_div,← div_eq_mul_one_div]
  apply add_le_add ((shrink p c v).trans (div_le_div_of_nonneg_right b (by positivity)))
  have k : T^β ≤ t₀^(β-δ)*T^δ := by
    rcases ht.1.eq_or_lt with rfl|u
    · simp [Real.zero_rpow z.ne',Real.zero_rpow (z.trans_le v).ne']
    · exact CoolRate.lower ⟨u,ht.2⟩ v
  exact (mul_le_mul_of_nonneg_left k c).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right i (Real.rpow_nonneg ht.1 _))

theorem entropy_estimate [IsFiniteMeasure τ]
    (z : 0 < t₀) (h : CoolLaw.Limits mg hα bd P x τ (excess x τ α)) :
    Estimate bd P x τ t₀ (entropy α) (fun T => Observable (valid mg 0 T) hα) := by
  obtain ⟨η,C,M,p,c,m,j⟩ := h.warm t₀
  obtain ⟨β,B,N,q,b,n,i⟩ := h.cold t₀ z
  let δ := min η β
  let R := max (max C B) (B*t₀^(β-δ))
  have cr : C ≤ R := (le_max_left ..).trans (le_max_left ..)
  have br : B ≤ R := (le_max_right ..).trans (le_max_left ..)
  refine ⟨δ,R,max M N,lt_min p q,c.trans cr,m.trans (le_max_left ..),?_⟩
  intro L hl T ht Q o
  rw [warm_entropy x hα,EdgeFormula.entropy_formula x hα]
  obtain ⟨a,d⟩ := i T ht L hl Q o
  refine ⟨?_,resize hl ht (lt_min p q) a b (min_le_right ..) br (le_max_right ..),
    fun θ v => (d θ v).trans (le_max_right ..)⟩
  intro ht'
  obtain ⟨u,w⟩ := j T ⟨ht',ht.2⟩ L hl Q o
  exact ⟨enlarge u ((shrink hl c (min_le_left ..)).trans (div_le_div_of_nonneg_right cr
    (by positivity))),fun θ v => (w θ v).trans (le_max_left ..)⟩

theorem variance_estimate [IsFiniteMeasure τ] (mg : Measurable g)
    (geo : CropGeometry.Regular D bd) (z : 0 < t₀)
    (w : SampleVariance.Hot bd P x τ) (v : Control bd P x τ t₀) :
    Estimate bd P x τ t₀ LayerTransfer.variance (fun T => EdgeOscillation.Observable (valid mg 0 T)) := by
  obtain ⟨η,C,p,c,j⟩ := w
  obtain ⟨β,B,q,b,i⟩ := v.cold
  obtain ⟨K,k,u⟩ := v.thermal
  obtain ⟨N,n,o⟩ := EdgeOscillation.bound geo
  let δ := min (min η β) (1/4)
  let R := max (max C B) (K*t₀^(1/4-δ))
  have hd : 0 < δ := lt_min (lt_min p q) (by norm_num)
  have cr : C ≤ R := (le_max_left ..).trans (le_max_left ..)
  have br : B ≤ R := (le_max_right ..).trans (le_max_left ..)
  have r := c.trans cr
  refine ⟨δ,R,N+R*(1+t₀^δ),hd,r,by positivity,?_⟩
  intro L hl T ht Q vq
  have hot (pos : 0 < T) :
      Error bd P (Surface.excess (occupation g 0 T)) L (variance D x τ L T) (R/L^δ) :=
    enlarge (j T pos L hl)
      ((shrink hl c ((min_le_left ..).trans (min_le_left ..))).trans
        (div_le_div_of_nonneg_right cr (by positivity)))
  have est : Error bd P (Surface.excess (occupation g 0 T)) L (profile D x τ L T)
      (R*(1/L^δ+T^δ)) := by
    rcases ht.1.eq_or_lt with e|t
    · subst T
      rw [profile,ite_eq_left rfl,Real.zero_rpow hd.ne',add_zero,← div_eq_mul_one_div]
      exact enlarge (i L hl)
        ((shrink hl b ((min_le_left ..).trans (min_le_right ..))).trans
          (div_le_div_of_nonneg_right br (by positivity)))
    · have a : T ∈ Ioc (0:ℝ) t₀ := ⟨t,ht.2⟩
      apply enlarge (center geo.op hl (hot t) (u L hl T a))
      rw [mul_add,← div_eq_mul_one_div]
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_left (CoolRate.lower a (show δ ≤ 1/4 from min_le_right ..)) k).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  rw [EdgeOscillation.eq vq,warm_variance,EdgeFormula.variance_formula]
  refine ⟨fun pos => ⟨hot pos,fun θ vθ => ?_⟩,est,fun θ vθ => ?_⟩
  · refine (o (valid mg 0 T) L hl θ vθ _).trans
      (add_le_add le_rfl ((hot pos).average.trans ?_))
    exact (div_le_self r (Real.one_le_rpow hl hd.le)).trans
      (le_mul_of_one_le_right r (le_add_of_nonneg_right (by positivity)))
  · refine (o (valid mg 0 T) L hl θ vθ _).trans (add_le_add le_rfl (est.average.trans ?_))
    exact mul_le_mul_of_nonneg_left (add_le_add
      (div_le_self zero_le_one (Real.one_le_rpow hl hd.le))
      (Real.rpow_le_rpow ht.1 ht.2 hd.le)) r

#print axioms entropy_estimate
#print axioms variance_estimate

end Lattice.EdgeSampling
