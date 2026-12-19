module

public import Continuum.UniformPacket

/-!
# Finite averages of operators and a bound for exceptional indices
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
namespace Continuum.FiniteAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {s : Finset ℕ} {f g : ℕ → E}

def mean (s : Finset ℕ) (f : ℕ → E) := (s.card:ℂ)⁻¹ • ∑ i ∈ s, f i

theorem constant (h : s.Nonempty) (v : E) : mean s (fun _ => v) = v := by
  have d : (s.card:ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr h
  rw [mean,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ d]

theorem sub (s : Finset ℕ) (f g : ℕ → E) :
    mean s (fun i => f i-g i) = mean s f-mean s g := by
  rw [mean,Finset.sum_sub_distrib,smul_sub]
  rfl

theorem scale (s : Finset ℕ) (f : ℕ → E) (z : ℂ) :
    mean s (fun i => z • f i) = z • mean s f := by
  rw [mean,← Finset.smul_sum,smul_comm]
  rfl

theorem apply (s : Finset ℕ) (A : ℕ → E →L[ℂ] E) (x : E) :
    mean s A x = mean s (fun i => A i x) := by
  rw [mean,_root_.smul_apply,_root_.sum_apply,mean]

theorem map (s : Finset ℕ) (T : E →L[ℂ] E) (f : ℕ → E) :
    T (mean s f) = mean s (fun i => T (f i)) := by
  rw [mean,map_smul,map_sum,mean]

theorem cost {bad : Finset ℕ} {A B : ℝ}
    (h : s.Nonempty) (a : 0 ≤ A) (b : 0 ≤ B)
    (small : ∀ i ∈ s, i ∉ bad → ‖f i‖ ≤ A) (global : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖mean s f‖ ≤ A + (s.card:ℝ)⁻¹ * (bad.card * B) := by
  have d : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  rw [mean,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ d,mul_add,
    mul_inv_cancel_left₀ d.ne']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, (A + if i ∈ bad then B else 0) := by
      refine Finset.sum_le_sum fun i e => ?_
      by_cases j : i ∈ bad
      · rw [ite_eq_left j]
        exact (global _ e).trans (le_add_of_nonneg_left a)
      rw [ite_eq_right j,add_zero]
      exact small _ e j
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card fun i e => (Finset.mem_filter.mp e).2)) b) _

end Continuum.FiniteAverage
