module

public import Continuum.WindowVariation

/-!
# The logarithmic field of three disjoint sets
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
namespace Continuum.WindowLog

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {z u v : ℝ}

variable (X Y Z) (z u v)

def label (x : E) := if x ∈ X.region then u else
  if x ∈ Y.region then v else if x ∈ Z.region then 1 else 0

def field (j : ℝ → ℝ) :=
  ((j u:ℝ) : ℂ) • vector X + (((j v:ℝ) : ℂ) • vector Y + ((j 1:ℝ) : ℂ) • vector Z)

def logarithm := field X Y Z u v (logWeight z)

variable {X Y Z z u v}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem allowed (X Y Z : Window E) (b : u ∈ unit) (c : v ∈ unit) (x : E) :
    label X Y Z u v x ∈ unit := by
  unfold label
  split_ifs
  · exact b
  · exact c
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_rfl,zero_le_one⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem left (_a : Cuts D X Y Z) (u v : ℝ) {x : E} (p : x ∈ X.region) :
    label X Y Z u v x = u := by simp [label,p]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem right (a : Cuts D X Y Z) (u v : ℝ) {x : E} (p : x ∈ Y.region) :
    label X Y Z u v x = v := by simp [label,p,Set.disjoint_right.mp a.xy p]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rule (a : Cuts D X Y Z) (u v : ℝ) {j : ℝ → ℝ} (h : j 0 = 0) (x : E) :
    (j u : ℂ) * mark X.region x + ((j v : ℂ) * mark Y.region x +
      (j 1 : ℂ) * mark Z.region x) = ↑(j (label X Y Z u v x)) := by
  by_cases l : x ∈ X.region
  · simp [mark,label,l,Set.disjoint_left.mp a.xy l,Set.disjoint_left.mp a.xz l]
  by_cases r : x ∈ Y.region
  · simp [mark,label,l,r,Set.disjoint_left.mp a.yz r]
  by_cases t : x ∈ Z.region <;> simp [mark,label,l,r,t,h]

theorem value (a : Cuts D X Y Z) (u v : ℝ) {j : ℝ → ℝ} (h : j 0 = 0) :
    field X Y Z u v j =ᵐ[volume] fun x => (j (label X Y Z u v x) : ℂ) := by
  let p := (j u : ℂ)
  let q := (j v : ℂ)
  let r := (j 1 : ℂ)
  filter_upwards [Lp.coeFn_add (p • vector X) (q • vector Y + r • vector Z),
    Lp.coeFn_add (q • vector Y) (r • vector Z),Lp.coeFn_smul p (vector X),
    Lp.coeFn_smul q (vector Y),Lp.coeFn_smul r (vector Z),WindowVariation.value X,
    WindowVariation.value Y,WindowVariation.value Z] with x l d e f g i k o
  rw [field,l,Pi.add_apply,d,Pi.add_apply,e,f,g,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,i,k,o]
  exact rule a u v h x

theorem evaluate (a : Cuts D X Y Z) (z u v : ℝ) :
    logarithm X Y Z z u v =ᵐ[volume] fun x => (logWeight z (label X Y Z u v x) : ℂ) :=
  value a u v (by simp [logWeight])

theorem data (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit) :
    Data (logarithm X Y Z z u v) (Real.log (price z)) := by
  have t := evaluate a z u v
  constructor
  · apply Lp.ext
    filter_upwards [Lp.coeFn_star (logarithm X Y Z z u v),t] with x l d
    rw [l]
    change conj _ = _
    rw [d,Complex.conj_ofReal]
  refine ⟨Real.log_nonneg (LogResolvent.unit h),Lp.aestronglyMeasurable _,?_⟩
  filter_upwards [t] with x e
  rw [e,Complex.norm_real,Real.norm_eq_abs]
  exact WavePrice.log_bound h (allowed _ _ _ b c _)

theorem transfer (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit)
    {ν : E} (n : ν ≠ 0) (s : ℝ) :
    cut X.region * response ν s (logarithm X Y Z z u v) * cut Y.region =
      factor z u v • (rotation ν (logarithm X Y Z z u v) *
      (cut X.region * band (lower ν s) * cut Y.region) *
      adjoint (rotation ν (logarithm X Y Z z u v))) := by
  rw [WavePrice.identity h b c]
  apply FlatPhase.transfer n (data a h b c) X.measurable Y.measurable
  · filter_upwards [evaluate a z u v] with x e d
    rw [e,left a u v d,Complex.ofReal_re]
  filter_upwards [evaluate a z u v] with x e d
  rw [e,right a u v d,Complex.ofReal_re]

theorem reverse (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit) (c : v ∈ unit)
    {ν : E} (n : ν ≠ 0) (s : ℝ) :
    cut Y.region * response ν s (logarithm X Y Z z u v) * cut X.region =
      factor z u v • (rotation ν (logarithm X Y Z z u v) *
      (cut Y.region * band (lower ν s) * cut X.region) *
      adjoint (rotation ν (logarithm X Y Z z u v))) := by
  rw [WavePrice.identity h b c,mul_comm (amplitude _)]
  apply FlatPhase.transfer n (data a h b c) Y.measurable X.measurable
  · filter_upwards [evaluate a z u v] with x e d
    rw [e,right a u v d,Complex.ofReal_re]
  filter_upwards [evaluate a z u v] with x e d
  rw [e,left a u v d,Complex.ofReal_re]

end Continuum.WindowLog
