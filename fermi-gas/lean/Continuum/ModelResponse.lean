module

public import Continuum.PacketModel

/-!
# Transporting both resolvent identities across two Hilbert spaces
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
namespace Continuum.ModelResponse

universe u
variable {H G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
theorem cutoff {P Q W D : G →L[ℂ] G} (h : Solves P Q W) (e : D*W = W) :
    Solves (P*D) (Q*D) W := by
  constructor
  · rw [left,mul_assoc Q D,e,← mul_assoc]
    exact congrArg (· * D) h.first
  rw [right,mul_assoc P D,mul_sub,mul_one,← mul_assoc D W,e,← mul_assoc W Q,
    show D - W*Q*D = (1-W*Q)*D by rw [sub_mul,one_mul]]
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * D) h.second)

omit [CompleteSpace H] [CompleteSpace G] in
theorem transport {P Q V : H →L[ℂ] H} {S T W : G →L[ℂ] G}
    {J : G →L[ℂ] H} (h : Solves P Q V) (k : Solves S T W)
    (e : ∀ x, V (J x) = J (W x)) (x : G) :
    Q (J x) - J (T x) =
      left Q V (P (J (right T W x)) - J (S (right T W x))) := by
  rw [map_sub,← mul_apply_eq_comp (left Q V),h.first,
    ← mul_apply_eq_comp S,k.second]
  simp only [left,right,sub_apply,mul_apply_eq_comp,e,map_sub]
  abel

section Families
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {b : Scale} {J : ℕ → Full E →L[ℂ] H} {P Q V : ℕ → H →L[ℂ] H}
variable {S T W : ℕ → Full E →L[ℂ] Full E}

omit [CompleteSpace H] in
theorem models (h : ∀ i, Solves (P i) (Q i) (V i))
    (k : ∀ i, Solves (S i) (T i) (W i)) (e : ∀ i x, V i (J i x) = J i (W i x))
    (m : Models b J P S) (v : Poly b V) (q : Poly b Q) (t : Preserves b T)
    (w : Preserves b W) : Models b J Q T := by
  refine ⟨q,t,fun {f} g => ?_⟩
  have a : Preserves b (fun i => right (T i) (W i)) :=
    Preserves.sub (Preserves.identity _) (Preserves.mul w t)
  have z : Poly b (fun i => left (Q i) (V i)) :=
    (Rates.Poly.constant b (1 : H →L[ℂ] H)).sub
      (q.product v (w := fun i => Q i*V i) (Eventually.of_forall fun _ => norm_mul_le _ _))
  apply (m.error (a g)).product z
  refine Eventually.of_forall fun i => ?_
  rw [transport (h i) (k i) (e i)]
  exact ((left (Q i) (V i)).le_opNorm _).trans (mul_comm _ _).le
end Families

end Continuum.ModelResponse
