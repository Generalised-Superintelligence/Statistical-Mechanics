module

public import Continuum.ModelResponse

/-!
# Moving the frequency origin in the window operators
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
namespace Continuum.PacketFrame

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

variable {ν : ℕ → E} {s : ℕ → ℝ}

variable (D : Window E)

def frame (a : E) := ZeroExtension.restrict volume D.region ∘L modulate a

def compress (T : Full E →L[ℂ] Full E) :=
  ZeroExtension.restrict volume D.region ∘L T ∘L pad volume D.region

def origin (D : Window E) : Full E :=
  indicatorConstLp 2 D.measurable (Band.finite D).ne (↑(Real.sqrt (unitMass E)) : ℂ)

theorem value (a : E) (f : Full E) :
    frame D a f =ᵐ[volume.restrict D.region] fun x => phase (angular a) x * f x :=
  (ZeroExtension.action _ _).trans (ae_restrict_of_ae (WholeSpace.acts a f))

theorem amplitude : origin D =ᵐ[volume]
    D.region.indicator (fun _ => (↑(Real.sqrt (unitMass E)) : ℂ)) := indicatorConstLp_coeFn

theorem wave (p : E) : frame D (frequency p) (origin D) = plane D p := by
  apply Lp.ext
  filter_upwards [value D (frequency p) (origin D),PlaneRows.amplitude D p,
    ae_restrict_of_ae (amplitude D),ae_restrict_mem D.measurable] with x a h w k
  rw [a,h,WholeSpace.cancel,w,indicator_of_mem k,mul_comm,FourierRows.wave,phase,phase,real_inner_comm]

theorem norm (a : E) (f : Full E) : ‖frame D a f‖ ≤ ‖f‖ :=
  (ZeroExtension.restrict_bound volume D.region (modulate a f)).trans
    (by rw [one_mul,WholeSpace.norm_modulate])

theorem commute {X : Dom D →L[ℂ] Dom D} {T : Full E →L[ℂ] Full E} {t : E → ℂ}
    (h : Acts X t) (k : Acts T t) (a : E) (f : Full E) :
    X (frame D a f) = frame D a (T f) := by
  apply Lp.ext
  filter_upwards [h (frame D a f),value D a f,value D a (T f),ae_restrict_of_ae (k f)]
    with x u v e w
  rw [u,v,e,w,mul_left_comm]

theorem label (X : Window E) (a : E) (f : Full E) :
    mask D X (frame D a f) = frame D a (cut X.region f) :=
  commute D (SpatialMask.acts _ _) (SpatialCut.acts X.measurable) _ _

theorem restore (a : E) (f : Full E) :
    pad volume D.region (frame D a f) = modulate a (cut D.region f) := by
  have e := DFunLike.congr_fun (SpatialCut.extension D.measurable) (modulate a f)
  exact e.trans (DFunLike.congr_fun (BoundedMultiplier.commute
    (SpatialCut.acts D.measurable) (WholeSpace.acts a)) f)

theorem fourier_cut (Γ : Window E) (a : E) (f : Full E) :
    projection D Γ (frame D a f) =
      frame D a (band (moved (occupied Γ) a) (cut D.region f)) := by
  rw [AngularBand.compression,comp_apply,comp_apply,restore,
    FrequencyCut.conjugate (AngularBand.measurable _)]
  rw [ZeroExtension.pad,adjoint_adjoint]
  rfl

theorem projection_bound (Γ : Window E) : ‖projection D Γ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [AngularBand.compression,comp_apply,comp_apply,one_mul]
  have e : adjoint (pad volume D.region) = ZeroExtension.restrict volume D.region :=
    adjoint_adjoint _
  rw [e]
  refine (ZeroExtension.restrict_bound _ _ _).trans ?_
  rw [one_mul]
  refine (FrequencyCut.norm (AngularBand.measurable Γ) _).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),ZeroExtension.inner D.measurable,
    inner_self_eq_norm_sq]

end Continuum.PacketFrame
