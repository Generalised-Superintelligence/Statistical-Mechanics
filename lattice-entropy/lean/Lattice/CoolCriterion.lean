module

public import Lattice.CoolSequence
public import Lattice.SamplingPolyExit

/-!
# Cooling entropy and the exact extra area cost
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
namespace Lattice.CoolCriterion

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

def exits (bd : Bornology.IsBounded D) (τ : Measure (Sphere (EuclideanSpace ℝ d)))
    (L : ℕ → ℝ) (θ : ℕ → d → ℝ) (h : Grid d) (E : ℝ) :=
  Tendsto (fun i => areaInv d (L i)*(crossings (sites bd (L i) (θ i)) h:ℝ)) atTop
    (𝓝 (width ((2:ℝ≥0∞)⁻¹ • τ) (vec h) + E))

def kernel (g : UnitAddTorus d → ℝ) := coeff (filled (Cooling.seaSet g 0))

def extra (g : UnitAddTorus d → ℝ) (E : Grid d → ℝ) (h : Grid d) :=
  Sampling.weight (kernel g) h * E h

def entropyError (bd : Bornology.IsBounded D) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (α b : ℝ)
    (L T : ℕ → ℝ) (θ : ℕ → (d → ℝ)) (Q : ℕ → Finset (Grid d) → ℝ) :=
  fun i => defect bd x τ α b (L i) (T i) (θ i) (Q i)

def varianceError (bd : Bornology.IsBounded D) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (L T : ℕ → ℝ) (θ : ℕ → (d → ℝ)) :=
  fun i => areaInv d (L i) * Surface.excess (occupation g 0 (T i)) (sites bd (L i) (θ i)) -
    profile D x τ (L i) (T i)

/-- The same exit condition controls both observables. The lower bound
for entropy uses the variance cost with coefficient one. -/
structure Result (bd : Bornology.IsBounded D) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (α b : ℝ) (L T : ℕ → ℝ)
    (θ : ℕ → (d → ℝ)) (Q : ℕ → Finset (Grid d) → ℝ) : Prop where
  entropy : Tendsto (entropyError bd x τ α b L T θ Q) atTop (𝓝 0) ↔
    ∀ h, kernel g h ≠ 0 → exits bd τ L θ h 0
  variance : Tendsto (varianceError bd x τ L T θ) atTop (𝓝 0) ↔
    ∀ h, kernel g h ≠ 0 → exits bd τ L θ h 0
  cost : ∀ E : Grid d → ℝ, (∀ h, exits bd τ L θ h (E h)) →
    (∀ h, 0 ≤ E h) ∧ Summable (extra g E) ∧
    Tendsto (varianceError bd x τ L T θ) atTop (𝓝 (∑' h, extra g E h)) ∧
    ∀ R, Tendsto (entropyError bd x τ α b L T θ Q) atTop (𝓝 R) → (∑' h, extra g E h) ≤ R

variable [Nonempty d]

theorem smooth (A : Partition U) (op : IsOpen D) (ne : D.Nonempty) (sm : Smooth (region D))
    (u : 0 < t₀) (z : CoolEntropy.Estimate mg hα bd (Sections D) x
      (Continuum.GraphArea.area A) t₀ b)
    (large : Tendsto sizes atTop atTop) (hl : ∀ i, 1 ≤ sizes i)
    (pos : ∀ i, 0 ≤ temps i) (cool : Tendsto temps atTop (𝓝 0))
    (shift : ∀ i, origins i ∈ unitCell)
    (o : ∀ i, Observable (valid mg 0 (temps i)) hα (obs i)) :
    Result bd x (Continuum.GraphArea.area A) α b sizes temps origins obs := by
  obtain ⟨K,h⟩ := ColdVariance.chosen_model A op bd sm
  have w (y : EuclideanSpace ℝ d) :
      |loss volume (region D) y - width (halfArea A) y| ≤ K*‖y‖^2 := by
    have fin : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bd.measure_lt_top
    have v := h.residue y
    rwa [Continuum.SpectralBody.deficit_eq (Atoms.opened op).measurableSet fin] at v
  have null := LevelCooling.zero_level x.haarChart x.lower
  constructor
  · unfold entropyError
    rw [CoolSequence.transfer op u z large pos cool o]
    simp only [exits,add_zero]
    exact EntropySampling.criterion_of_width D op bd sm large hl shift mg null pos cool hα o
      (halfArea A) K w
  · simp only [exits,add_zero]
    exact CrossCriterion.criterion A x op bd ne sm large hl pos cool shift
  · intro E count
    obtain ⟨p,s,j⟩ := CrossCriterion.extra_cost A x op bd ne sm large hl pos cool shift E count
    refine ⟨p,s,j,?_⟩
    intro R r
    have c := (CoolSequence.transfer op u z large pos cool o).mp r
    exact (EntropySampling.extra_cost D op bd sm large hl shift mg null pos cool hα o
      (halfArea A) K w E count c).2.2.2

#print axioms smooth

omit [Nonempty d] in
theorem uniform_variance (u : 0 < t₀) (v : Control bd True x τ t₀)
    (w : SampleVariance.Hot bd True x τ)
    (large : Tendsto sizes atTop atTop)
    (pos : ∀ i, 0 ≤ temps i) (cool : Tendsto temps atTop (𝓝 0))
    (shift : ∀ i, origins i ∈ unitCell) :
    Tendsto (varianceError bd x τ sizes temps origins) atTop (𝓝 0) := by
  obtain ⟨β,C,hβ,hC,q₀⟩ := v.cold
  obtain ⟨K,hK,th⟩ := v.thermal
  obtain ⟨η,B,hη,hB,qT⟩ := w
  have j := ((CoolLimit.sizes hβ C).comp large).add
    (((CoolLimit.sizes hη B).comp large).add
      ((((Real.continuousAt_rpow_const 0 (1/4:ℝ) (Or.inr (by norm_num))).tendsto.comp
        cool)).const_mul K))
  simp only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,add_zero,Function.comp_def] at j
  apply squeeze_zero_norm' _ j
  filter_upwards [large.eventually (eventually_ge_atTop 1),cool.eventually (gt_mem_nhds u)]
    with i hi ti
  have a := pos i
  rw [Real.norm_eq_abs]
  unfold varianceError
  rcases a.eq_or_lt with h|h
  · rw [← h,profile,ite_eq_left rfl]
    exact ((q₀ _ hi).sample trivial _ (shift i)).trans (le_add_of_nonneg_right (by positivity))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (abs_sub_le _ (variance D x τ (sizes i) (temps i)) _).trans
      (add_le_add ((qT _ h _ hi).sample trivial _ (shift i)) (th _ hi _ ⟨h,le_of_lt ti⟩))

theorem poly (A : CrossPoly.Cover (region D)) (op : IsOpen D) (ne : D.Nonempty)
    (ro : interior (closure (region D)) = region D) (u : 0 < t₀)
    (z : CoolEntropy.Estimate mg hα bd True x (CrossPoly.area A) t₀ b)
    (large : Tendsto sizes atTop atTop)
    (pos : ∀ i, 0 ≤ temps i) (cool : Tendsto temps atTop (𝓝 0))
    (shift : ∀ i, origins i ∈ unitCell)
    (o : ∀ i, Observable (valid mg 0 (temps i)) hα (obs i)) :
    Result bd x (CrossPoly.area A) α b sizes temps origins obs := by
  obtain ⟨_,m⟩ := CrossPoly.spectral_models A (Atoms.opened op) (Atoms.bounded bd) ro
  let := CrossPoly.halfArea_finite A (Atoms.opened op) (Atoms.bounded bd)
  have eq := CrossVariance.normals_of_model op bd m
  have flat : SamplingPoly.FlatBoundary (region D) := ⟨A.F,A.unit,fun y hy => A.contains y hy⟩
  have k (h : Grid d) : exits bd (CrossPoly.area A) sizes origins h 0 := by
    have t := SamplingPoly.exit_limit D op bd flat ro large shift h
    rw [eq] at t
    rwa [exits,add_zero]
  have e := CoolSequence.point u z trivial large pos cool shift o
  have v := uniform_variance u (CoolVariance.poly x A op bd ne ro t₀)
    (SampleVariance.poly x A op bd ne ro) large pos cool shift
  refine ⟨iff_of_true e (fun h _ => k h),iff_of_true v (fun h _ => k h),?_⟩
  intro E c
  have hz (h : Grid d) : E h = 0 := by
    have j := tendsto_nhds_unique (c h) (k h)
    exact add_left_cancel j
  have q : extra g E = fun _ => 0 := by funext h;simp [extra,hz]
  rw [q]
  simp only [hz,tsum_zero]
  exact ⟨fun _ => le_rfl,summable_zero,v,fun _ a => (tendsto_nhds_unique e a).le⟩

#print axioms poly

omit [Nonempty d] in
theorem tail {r : ℕ → ℝ} (same : sizes =ᶠ[atTop] r)
    (z : Result bd x τ α b r temps origins obs) :
    Result bd x τ α b sizes temps origins obs := by
  have e : entropyError bd x τ α b sizes temps origins obs =ᶠ[atTop]
      entropyError bd x τ α b r temps origins obs := by
    filter_upwards [same] with i hi
    rw [entropyError,entropyError,hi]
  have v : varianceError bd x τ sizes temps origins =ᶠ[atTop]
      varianceError bd x τ r temps origins := by
    filter_upwards [same] with i hi
    rw [varianceError,varianceError,hi]
  have a (h : Grid d) (k : ℝ) : exits bd τ sizes origins h k ↔ exits bd τ r origins h k := by
    apply tendsto_congr'
    filter_upwards [same] with i hi
    rw [hi]
  constructor
  · simp only [tendsto_congr' e,a]
    exact z.entropy
  · simp only [tendsto_congr' v,a]
    exact z.variance
  · intro E c
    obtain ⟨m,n,p,q⟩ := z.cost E (fun h => (a h _).mp (c h))
    exact ⟨m,n,(tendsto_congr' v).mpr p,fun R h => q R ((tendsto_congr' e).mp h)⟩

theorem smooth_sequence (A : Partition U) (op : IsOpen D) (ne : D.Nonempty)
    (sm : Smooth (region D)) (u : 0 < t₀)
    (z : CoolEntropy.Estimate mg hα bd (Sections D) x (Continuum.GraphArea.area A) t₀ b)
    (large : Tendsto sizes atTop atTop)
    (pos : ∀ i, 0 ≤ temps i) (cool : Tendsto temps atTop (𝓝 0))
    (shift : ∀ i, origins i ∈ unitCell)
    (o : ∀ i, Observable (valid mg 0 (temps i)) hα (obs i)) :
    Result bd x (Continuum.GraphArea.area A) α b sizes temps origins obs := by
  have s : sizes =ᶠ[atTop] (fun i => max 1 (sizes i)) :=
    (large.eventually (eventually_ge_atTop 1)).mono (fun _ h => (max_eq_right h).symm)
  exact tail s (smooth A op ne sm u z (large.congr' s) (fun _ => le_max_left ..)
    pos cool shift o)

#print axioms smooth_sequence

end Lattice.CoolCriterion
