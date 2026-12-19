module

public import Lattice.ColdComparison
public import Continuum.IntervalArea
public import Continuum.IntervalValue
public import Continuum.ReflectionTrace

/-!
# Explicit continuum excess in the lattice normalization

The averaged comparison trace uses the sea in cycles and the spatial
window in reflected angular units. Reflection is invisible to the
trace. Moving the positive dilation gives precisely the continuum
excess at scale 2πL, whose dimensional normalization cancels the
factor (2π)^{-n} in the calibrated coefficient.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace
open scoped Classical Pointwise RealInnerProductSpace ENNReal
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.ProjectedArea (half)
open Continuum.Directions (Sphere)
open Continuum.TraceExcess (value weight)
open Continuum.Renyi (entropy)
open Lattice.Rescale (areaInv)
open Lattice.Atoms (region)
open Lattice.ColdFrame (E window spatial)
namespace Lattice.ColdConstant

variable {d : Type*} [Fintype d] {D Γ : Set (d → ℝ)}

theorem window_ext {A B : Window (E d)} (h : A.region=B.region) : A=B := by
  cases A
  cases B
  cases h
  rfl

theorem spatial_scale (op : IsOpen D) (bnd : Bornology.IsBounded D) {L : ℝ} (hL : 0 < L) :
    spatial op bnd L hL = scale (window op.measurableSet bnd) (-(2*Real.pi*L)) := by
  apply window_ext
  rw [ColdFrame.spatial_region op bnd L hL]
  change (-(2*Real.pi)*L) • region D = (-(2*Real.pi*L)) • region D
  rw [neg_mul]

theorem scale_neg (W : Window (E d)) (r : ℝ) : scale W (-r) = scale (scale W r) (-1) := by
  apply window_ext
  change (-r) • W.region = (-1:ℝ) • (r • W.region)
  rw [smul_smul,neg_one_mul]

theorem model_excess (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) {L : ℝ} (hL : 0 < L) (α : ℝ) :
    ColdComparison.model m bd op bnd L (entropy α) -
      weight α * ColdComparison.model m bd op bnd L LayerTransfer.variance =
      value α (window m bd) (spatial op bnd L hL) := by
  simp only [ColdComparison.model,dite_eq_left hL]
  change Continuum.Band.trace (window m bd) (spatial op bnd L hL) (entropy α) -
      weight α * Continuum.Band.trace (window m bd) (spatial op bnd L hL) Continuum.VarianceResolvent.variance =
    Continuum.Band.trace (window m bd) (spatial op bnd L hL) (entropy α) -
      Continuum.Band.trace (window m bd) (spatial op bnd L hL) Continuum.VarianceResolvent.variance * weight α
  ring

/-- Convert the actual comparison window to a positive continuum dilation,
without transporting either half-normal measure. -/
theorem model_scaled (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ColdComparison.model m bd op bnd L (entropy α) -
      weight α * ColdComparison.model m bd op bnd L LayerTransfer.variance =
      value α (window op.measurableSet bnd) (scale (window m bd) (2*Real.pi*L)) := by
  rw [model_excess m bd op bnd hL,spatial_scale op bnd hL,
    Continuum.TraceExcess.exchange hα (window m bd),scale_neg,
    Continuum.ReflectionTrace.even _ _ hα,
    Continuum.ScalarChange.dilation (by positivity : 2*Real.pi*L ≠ 0) hα]

theorem dimension : Module.finrank ℝ (E d) = Fintype.card d := by
  rw [(WithLp.linearEquiv 2 ℝ (d → ℝ)).finrank_eq,Module.finrank_pi]

theorem normalized_model (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) {L α : ℝ} (hL : 0 < L) (hα : 0 < α)
    {n : ℕ} (hn : Fintype.card d=n+1) :
    areaInv d L*(ColdComparison.model m bd op bnd L (entropy α) -
      weight α * ColdComparison.model m bd op bnd L LayerTransfer.variance) =
      (2*Real.pi)^n * Continuum.ExcessLimit.normalized α (window op.measurableSet bnd) (window m bd) n (2*Real.pi*L) := by
  rw [model_scaled m bd op bnd hL hα,areaInv,hn,pow_succ,Continuum.ExcessLimit.normalized,mul_pow]
  field_simp [hL.ne',Real.pi_ne_zero]
  ring

/-- The calibrated interval excess, with the variance contribution removed. -/
def intervalFactor (α : ℝ) : ℝ :=
  Continuum.ChordEntropy.paperConstant α -
    Continuum.ChordEntropy.b α*(1+Real.eulerMascheroniConstant)

variable {U : Finset (Patch (region D))} {V : Finset (Patch (region Γ))}

/-- The half-normal measure of a partition, independent of the proof that
its underlying region forms a measurable bounded window. -/
def halfArea {Q : Set (E d)} {P : Finset (Patch Q)} (a : Partition P) :
    Measure (Sphere (E d)) := (2:ℝ≥0∞)⁻¹ • Continuum.GraphArea.area a

theorem halfArea_eq (W : Window (E d)) {P : Finset (Patch W.region)} (a : Partition P) :
    halfArea a = half (D := W) a := rfl

/-- Explicit geometric coefficient in the lattice cycles normalization. -/
def prediction (A : Partition U) (G : Partition V) (α : ℝ) : ℝ :=
  intervalFactor α * Continuum.CauchyPair.slope (halfArea A) (halfArea G)

theorem prediction_half (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (A : Partition U) (G : Partition V) (α : ℝ) :
    prediction A G α = intervalFactor α * Continuum.CauchyPair.slope
      (half (D := window op.measurableSet bnd) A) (half (D := window m bd) G) := rfl

theorem prediction_double_integral (A : Partition U) (G : Partition V) (α : ℝ) :
    prediction A G α = intervalFactor α *
      ∫ u : Sphere (E d), (∫ v : Sphere (E d), |⟪(u:E d),(v:E d)⟫_ℝ| ∂halfArea G) ∂halfArea A := by
  simp only [prediction,Continuum.CauchyPair.slope,Continuum.Directions.width,real_inner_comm]

/-- The continuum model in lattice normalization converges to the explicit
interval constant times the pair of half-normal measures. Every choice
of graph partition satisfies the same formula. -/
theorem limit [Nonempty d] (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (A : Partition U) (G : Partition V)
    (sD : Smooth (region D)) (sΓ : Smooth (region Γ)) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℝ => areaInv d L*(ColdComparison.model m bd op bnd L (entropy α) -
      weight α * ColdComparison.model m bd op bnd L LayerTransfer.variance)) atTop (𝓝 (prediction A G α)) := by
  let n := Fintype.card d-1
  have hn : Fintype.card d=n+1 := by dsimp only [n]; have h := Fintype.card_pos (α := d); omega
  have dim : Module.finrank ℝ (E d)=n+1 := dimension.trans hn
  let X := window op.measurableSet bnd
  let W := window m bd
  have hlimit : Tendsto (Continuum.ExcessLimit.normalized α X W n) atTop
      (𝓝 (Continuum.ExcessLimit.coefficient α X W n)) :=
    Continuum.ExcessLimit.limit hα sD sΓ dim
  have ht : Tendsto (fun L : ℝ => 2*Real.pi*L) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < 2*Real.pi) tendsto_id
  have hscaled := (hlimit.comp ht).const_mul ((2*Real.pi)^n)
  have eq : (2*Real.pi)^n * Continuum.ExcessLimit.coefficient α X W n = prediction A G α := by
    rw [Continuum.IntervalArea.coefficient A G hα sD sΓ dim,
      Continuum.IntervalValue.explicit hα,prediction_half m bd op bnd,intervalFactor]
    field_simp [Real.pi_ne_zero]
  rw [eq] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (normalized_model m bd op bnd hL hα hn).symm

/-- The coefficient is independent of the chart partition. This is useful
when the variance and the entropy excess have been calibrated using different atlases. -/
theorem prediction_independent [Nonempty d] (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {U' : Finset (Patch (region D))} {V' : Finset (Patch (region Γ))}
    (A : Partition U) (G : Partition V) (A' : Partition U') (G' : Partition V')
    (sD : Smooth (region D)) (sΓ : Smooth (region Γ)) {α : ℝ} (hα : 0 < α) :
    prediction A G α = prediction A' G' α :=
  tendsto_nhds_unique (limit m bd op bnd A G sD sΓ hα) (limit m bd op bnd A' G' sD sΓ hα)

end Lattice.ColdConstant
