module

public import Continuum.MarkedSea

/-!
# Uniform multiplier estimates for moving triples of sets
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
open Continuum.Rates (Scale Poly Rapid)
open Continuum.SmoothFamily (Movable)
open Continuum.MultiplierFamily (Spatial)
open Continuum.RegularPacket (Regular)
open Continuum.HardySplit (lower)
open Continuum.HardyLog (Data part first)
open Continuum.LipFamily (LipschitzOn)
open Continuum.FlatPhase (spin rotation)
open Continuum.FlatResponse (response)
open Continuum.PacketModel (Models Preserves)
open Continuum.DressedProjection (Solves left right)
open Continuum.Band (Window Dom)
open Continuum.PlaneRows (plane fourier projection)
open Continuum.ZeroExtension (pad)
open Continuum.CountKernel (unitMass)
open Continuum.SpatialMask (mask)
open Continuum.AngularBand (occupied)
open Continuum.PacketFrame (frame compress)
open Continuum.SquareFTC (unit)
open Continuum.RealResolvent (price)
open Continuum.WaveComparison (factor primary secondary)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WaveMask (pencil potential)
open Continuum.WaveResponse (deformed forward)
open Continuum.FlatPhase (amplitude)
open Continuum.SeparableResponse (attenuation)
open Continuum.SignedDuality (spec)
open Continuum.TraceDefect (Cross)
open Continuum.WindowVariation (Variation vector)
open Continuum.WavePrice (logWeight)
open Continuum.WindowLog (label logarithm)
open Continuum.FullPotential (operator)
open Continuum.MarkedSea (Problem cost gain base actual localWeight globalWeight logField
  direct reverse primaryOp secondaryOp Target)
namespace Continuum.SeaFamily

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {b : Scale} {p : ℕ → Problem D} {a ν : ℕ → E} {s : ℕ → ℝ}

structure Control (b : Scale) (p : ℕ → Problem D) : Prop where
  price : Poly b (fun i => cost (p i))
  domain : Regular b (fun _ => vector D)
  origin : Regular b (fun _ => PacketFrame.origin D)
  first : Regular b (fun i => vector (p i).X)
  second : Regular b (fun i => vector (p i).Y)
  third : Regular b (fun i => vector (p i).Z)

theorem control {M N : ℝ} (d : Variation D N)
    (r : Poly b (fun i => cost (p i))) (h : ∀ i, MarkedSea.Bounded (p i) M) :
    Control b p := by
  refine ⟨r,WindowVariation.regular (D := D) b (fun _ => Set.Subset.rfl) (fun _ => d),
    WindowVariation.origin b d,?_,?_,?_⟩
  · exact WindowVariation.regular b (fun i => MarkedSea.x_inside (p i)) (fun i => (h i).1)
  · exact WindowVariation.regular b (fun i => MarkedSea.y_inside (p i)) (fun i => (h i).2.1)
  exact WindowVariation.regular b (fun i => MarkedSea.z_inside (p i)) (fun i => (h i).2.2)

theorem Control.frame (h : Control b p) : Spatial b (fun _ => cut D.region) :=
  WindowVariation.spatial (W := fun _ => D) h.domain.toMovable

theorem Control.x (h : Control b p) : Spatial b (fun i => cut (p i).X.region) :=
  WindowVariation.spatial (W := fun i => (p i).X) h.first.toMovable

theorem Control.y (h : Control b p) : Spatial b (fun i => cut (p i).Y.region) :=
  WindowVariation.spatial (W := fun i => (p i).Y) h.second.toMovable

theorem Control.coefficient (h : Control b p) : Poly b (fun i => gain (p i)) :=
  h.price.of_le (Eventually.of_forall fun i => MarkedSea.gain_norm (p i))

theorem Control.localSize (h : Control b p) : Poly b (fun i => localWeight (p i)) :=
  (h.price.mul (Rates.Poly.constant b 3)).of_le (Eventually.of_forall fun _ => MarkedSea.local_norm _)

theorem Control.actualSize (h : Control b p) : Poly b (fun i => actual (p i)) :=
  h.price.of_le (Eventually.of_forall fun _ => MarkedSea.actual_norm _)

theorem Control.movable (h : Control b p) {j : ℕ → ℝ → ℝ}
    (r : ∀ i t, t ∈ unit → |j i t| ≤ cost (p i)) :
    Movable b (fun i => WindowLog.field (p i).X (p i).Y (p i).Z (p i).u (p i).v (j i)) := by
  have m (w : ℕ → ℝ) (k : ∀ i, w i ∈ unit) :
      Poly b (fun i => (↑(j i (w i)) : ℂ)) := by
    refine h.price.of_le (Eventually.of_forall fun i => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact r _ _ (k _)
  exact (h.first.toMovable.smul (m _ fun i => (p i).first)).add
    ((h.second.toMovable.smul (m _ fun i => (p i).second)).add
      (h.third.toMovable.smul (m (fun _ => 1) fun _ => ⟨zero_le_one,le_rfl⟩)))

theorem Control.logarithm (h : Control b p) : Movable b (fun i => logField (p i)) := by
  apply h.movable (j := fun i => logWeight (p i).z)
  intro i t w
  refine (WavePrice.log_bound (p i).positive w).trans ?_
  exact (Real.log_le_sub_one_of_pos (MarkedSea.price_pos (p i))).trans (by linarith)

theorem Control.weight (h : Control b p) : Spatial b (fun i => globalWeight (p i)) := by
  let j (i : ℕ) (t : ℝ) := t * (p i).z
  have m (i : ℕ) (t : ℝ) (l : t ∈ unit) : |j i t| ≤ cost (p i) := by
    unfold j
    rw [abs_mul,abs_of_nonneg l.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) l.2).trans (WavePrice.parameter (p i).positive)
  refine ⟨h.price.of_le (Eventually.of_forall fun _ => MarkedSea.global_norm _),_,_,
    Rates.Poly.constant b (0:ℂ),h.movable m,?_⟩
  intro i
  refine Multipliers.congr (FullPotential.acts (p i).cuts _ _ _) ?_
  filter_upwards [WindowLog.value (p i).cuts (p i).u (p i).v (j := j i) (zero_mul _)] with x e
  rw [zero_add,e]

theorem Control.exp (h : Control b p) :
    Poly b (fun i => Real.exp (Real.log (cost (p i))/2)) := by
  refine h.price.of_le (Eventually.of_forall fun i => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact WavePrice.cost (p i).positive

end Continuum.SeaFamily
