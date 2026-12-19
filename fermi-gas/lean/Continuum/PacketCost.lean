module

public import Continuum.PatchComparison

/-!
# A uniform price bound for the two residuals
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
open Continuum.SeaFamily (Control)
open Continuum.FlatModel (plain dressed turn)
open Continuum.TangentFit (Fit test)
open Continuum.BalancedPair (Balanced)
open Continuum.PacketBound (Small)
open Continuum.PatchComparison (L R Matches)
namespace Continuum.PacketCost

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} (p : Problem D) {W T : Dom D →L[ℂ] Dom D}

def side := 1+cost p*(cost p*3)
def top := side p*(cost p+cost p)*side p
def bottom := cost p+cost p

theorem component {A B : Dom D →L[ℂ] Dom D} {x y : ℝ}
    (a : ‖A‖ ≤ x) (b : ‖B‖ ≤ y) : ‖A*B‖ ≤ x*y :=
  (norm_mul_le _ _).trans (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a))

theorem one (D : Window E) : ‖(1 : Dom D →L[ℂ] Dom D)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun _ => (one_mul _).symm.le)

theorem top_right : ‖right (actual p) (localWeight p)‖ ≤ side p := by
  unfold right side
  rw [mul_comm (cost p)]
  exact (norm_sub_le _ _).trans (add_le_add (one D)
    (component (MarkedSea.local_norm p) (MarkedSea.actual_norm p)))

theorem top_left : ‖left (actual p) (localWeight p)‖ ≤ side p :=
  (norm_sub_le _ _).trans (add_le_add (one D)
    (component (MarkedSea.actual_norm p) (MarkedSea.local_norm p)))

theorem top_bound (d : ‖T‖ ≤ 1) : ‖primaryOp p T‖ ≤ top p := by
  have b : ‖gain p • T‖ ≤ cost p := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) d).trans (MarkedSea.gain_norm p)
  have k : ‖forward D p.X p.Y (actual p)-gain p • T‖ ≤ cost p+cost p :=
    (norm_sub_le _ _).trans (add_le_add ((ResponseNorm.sandwich _ _ _ _).trans
      (MarkedSea.actual_norm p)) b)
  have t := component (component (component (component (top_right p) (SpatialMask.bound D p.X))
    k) (SpatialMask.bound D p.Y)) (top_left p)
  rw [mul_one,mul_one] at t
  exact t

theorem bottom_bound (d : ‖T‖ ≤ cost p) : ‖secondaryOp p T‖ ≤ bottom p := by
  have b : ‖gain p • forward D p.Y p.X (base p)‖ ≤ cost p := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((ResponseNorm.sandwich _ _ _ _).trans
      (MarkedSea.base_norm p))).trans (MarkedSea.gain_norm p)
  have t := component (component (SpatialMask.bound D p.Y)
    ((norm_sub_le _ _).trans (add_le_add d b))) (SpatialMask.bound D p.X)
  rw [one_mul,mul_one] at t
  exact t

theorem first (d : ‖W‖ ≤ 1) : ‖L p W‖ ≤ 1 := by
  have e : ‖adjoint W‖ ≤ 1 := (adjoint.norm_map _).le.trans d
  simpa only [L,one_mul] using component (component d (MarkedSea.direct_norm p)) e

theorem second (d : ‖W‖ ≤ 1) : ‖R p W‖ ≤ cost p := by
  have e : ‖adjoint W‖ ≤ 1 := (adjoint.norm_map _).le.trans d
  simpa only [R,one_mul,mul_one] using component (component e (MarkedSea.reverse_norm p)) d

theorem evaluate {t : ℝ} (h : ‖T‖ ≤ t) : Small T (t*PlaneRows.radius D) := by
  intro x
  exact (T.le_of_opNorm_le h _).trans (by rw [PlaneRows.length])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem total : top p + ‖gain p‖ * bottom p ≤ 34*cost p^5 := by
  have c := MarkedSea.unit_cost p
  have a := MarkedSea.price_pos p
  have t : side p ≤ 4*cost p^2 := by
    unfold side
    nlinarith
  have g : 0 ≤ side p := by unfold side; positivity
  have u := MarkedSea.gain_norm p
  calc
    _ ≤ (4*cost p^2)*(cost p + cost p)*(4*cost p^2) + cost p*(cost p+cost p) := by
      unfold top bottom
      gcongr
    _ = 32*cost p^5+2*cost p^2 := by ring
    _ ≤ _ := by linarith [pow_le_pow_right₀ c (show 2 ≤ (5:ℕ) by norm_num)]

def constant (D : Window E) := 1 + 34*PlaneRows.radius D

theorem constant_bound (D : Window E) : 1 ≤ constant D :=
  le_add_of_nonneg_right (by unfold PlaneRows.radius; positivity)

theorem coarse : Target p (constant D * cost p^(5:ℝ)) := by
  have t : ‖(0 : Dom D →L[ℂ] Dom D)‖ ≤ 1 := (norm_zero (E := Dom D →L[ℂ] Dom D)).le.trans zero_le_one
  refine ⟨_,_,_,_,PatchComparison.balanced p 0,evaluate (top_bound p (first p t)),
    evaluate (bottom_bound p (second p t)),?_⟩
  have d : 0 ≤ PlaneRows.radius D := Real.sqrt_nonneg _
  have e := MarkedSea.price_pos p
  change _ + ‖gain p‖ * _ ≤ _
  rw [← mul_assoc,← add_mul,show (5:ℝ) = (↑(5:ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_right (total p) d).trans ?_
  unfold constant
  nlinarith [show 0 ≤ cost p^5 by positivity]

end Continuum.PacketCost
