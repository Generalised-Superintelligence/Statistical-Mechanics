module

public import Lattice.WarmVariance
public import Continuum.ThresholdRays

/-!
# Thermal number variance from a regular defining function

The hypotheses on the chart concern the geometry of g alone. The
probability law specifies the occupation at every width. There is no
assumption on Fourier coefficients of the occupation or on the
accuracy of a local model of its squared increments.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular Lattice.Wrapped Lattice.Momentum
open Continuum.Directions Continuum.GeometricExpansion
open Continuum.WarmComparison Continuum.ReferenceMoment Continuum.ThermalPair
open Continuum.ThermalRays Continuum.ThresholdRays Continuum.ThresholdBand
open Continuum.ThresholdOverlap Continuum.ThresholdProfile
open Continuum.FirstVariation Lattice.LocalIncrement
namespace Lattice.ThresholdVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)}
  {m : Measure ℝ} [IsProbabilityMeasure m] {g : UnitAddTorus d → ℝ} {K δ R r : ℝ}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ]

def shift (g : UnitAddTorus d → ℝ) (y : EuclideanSpace ℝ d) (z : UnitAddTorus d) :=
  g (z+rotate y)

def occupation (m : Measure ℝ) (g : UnitAddTorus d → ℝ) (δ : ℝ) :=
  survival m δ ∘ g

def prediction (σ : Measure X) (S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d))
    (m : Measure ℝ) (g : UnitAddTorus d → ℝ) (D : Set (d → ℝ))
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (δ R : ℝ) :=
  Continuum.BoundaryMoment.integral τ (increment (occupation m g δ)) +
    adjustment σ S m (loss volume (region D)) (variation volume (region D)) (R*δ)

variable (a : Chart volume σ S g (shift g) K r) (b : Regular m K) (w : Decay m)

include a

omit [IsFiniteMeasure σ] in
theorem admissible (m : Measure ℝ) [IsProbabilityMeasure m] (δ : ℝ) :
    Occupation (occupation m g δ) :=
  ⟨(Continuum.ThresholdOverlap.monotone m δ).measurable.comp a.regular,fun _ => Continuum.ThresholdOverlap.range ..⟩

include b

theorem template (p : 0 < δ) :
    Template (spectrum (occupation m g δ)) (rays σ (data S w p))
      (allowance σ (Continuum.ThresholdBand.cost a) r) := by
  have ha := admissible a m δ
  let _ := Atoms.finite ha
  have u := a.positive
  let q := data S w p
  let ρ := rays σ q
  let _ : IsFiniteMeasure ρ := Continuum.ThermalRays.finite σ q
  refine ⟨(LocalIncrement.mass ha).trans (le_trans (le_max_left ..) (le_trans (le_max_left ..)
    (le_max_right ..))),envelope σ _ (le_trans (le_max_right ..) (le_trans (le_max_left ..)
      (le_max_right ..))),first σ _,fun y => ?_⟩
  rcases le_total ‖y‖ r with l|l
  · rw [identity ha,local_model]
    exact (local_bound a b p l).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  have z : |deficit (spectrum (occupation m g δ)) y - deficit ρ y| ≤ 2+2*σ.real univ := by
    have m : ρ.real univ ≤ σ.real univ := Continuum.ThermalRays.mass σ q
    exact (abs_sub ..).trans ((add_le_add (cap _ _) (cap _ _)).trans
      (by linarith only [m,LocalIncrement.mass ha]))
  have v := (Continuum.RayReference.ordinary ρ y).trans
    (mul_le_mul_of_nonneg_right (Continuum.ThermalRays.mass σ q) (sq_nonneg _))
  rw [abs_sub_comm] at v
  have g : 2+2*σ.real univ ≤ (2+2*σ.real univ)/r^2*‖y‖^2 :=
    (div_mul_cancel₀ _ (by positivity : r^2 ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le l _) (by positivity))
  refine (abs_sub_le _ (deficit ρ y) _).trans ((add_le_add (z.trans g) v).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (le_max_right ..) (le_max_right ..)) (sq_nonneg _)

variable (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
  (h : Continuum.VarianceArea.Normals (region D) τ)
include cv op bnd ne h

theorem identify (p : 0 < δ) (l : 0 < R) :
    ThermalVariance.prediction D (occupation m g δ) (rays σ (data S w p)) R =
      prediction σ S m g D τ δ R := by
  let _ := Atoms.finite (admissible a m δ)
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨_,n⟩ := ThermalVariance.model cv op bnd ne h
  obtain ⟨_,q⟩ := Continuum.PositiveLoss.coercive (Atoms.opened op)
    (Atoms.bounded bnd) (Atoms.nonempty ne)
  have i := inherit_moment (template a b w p) n q
  rw [← ThermalVariance.formula op bnd h,forecast,
    Continuum.ThresholdRays.correction σ S w n p l,prediction,
    ← funext (identity (admissible a m δ)),Continuum.BoundaryMoment.identity i τ,
    funext (deficit_eq (Atoms.opened op).measurableSet f),funext h]

include w
variable [Nonempty d]

theorem crossover :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ θ ∈ unitCell,
      |areaInv d R * excess (occupation m g δ) (sites bnd R θ) - prediction σ S m g D τ δ R| ≤
        C / R^(1/3:ℝ) := by
  obtain ⟨C,c,q⟩ := ThermalVariance.uniform cv op bnd ne
    (allowance σ (Continuum.ThresholdBand.cost a) r)
  refine ⟨C,c,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),q] with R l u
  intro δ p θ ht
  rw [← identify a b w cv op bnd ne h p l]
  exact u _ (admissible a m δ) _ (template a b w p) θ ht

end Lattice.ThresholdVariance
