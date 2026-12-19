module

public import Continuum.PacketFrame

/-!
# Projection and multiplier models at a moving frequency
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
namespace Continuum.FrameModel

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

variable {ν : ℕ → E} {s : ℕ → ℝ}

variable (D : Window E)

theorem size (T : Full E →L[ℂ] Full E) : ‖compress D T‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  have a : ‖pad volume D.region x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),ZeroExtension.inner D.measurable,
      inner_self_eq_norm_sq]
  refine (ZeroExtension.restrict_bound _ _ _).trans ?_
  rw [one_mul]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left a.le (norm_nonneg T))

-- Work in abstract Hilbert spaces so that kernel replay never needs to
-- unfold the concrete L² structures to compare the two compositions.
private theorem sandwich {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (s : H →L[ℂ] K) (t : H →L[ℂ] H) :
    adjoint (s ∘L t ∘L adjoint s) = s ∘L adjoint t ∘L adjoint s := by
  simp only [adjoint_comp,adjoint_adjoint,comp_assoc]

theorem adj (T : Full E →L[ℂ] Full E) :
    adjoint (compress D T) = compress D (adjoint T) :=
  sandwich (ZeroExtension.restrict volume D.region) T

theorem identity (t : Full E →L[ℂ] Full E) {d : E → ℂ} (a : E)
    (h : Acts t d) (f : Full E) : frame D a (t (cut D.region f)) = frame D a (t f) := by
  apply Lp.ext
  filter_upwards [PacketFrame.value D a (t (cut D.region f)),PacketFrame.value D a (t f),
    ae_restrict_of_ae (h (cut D.region f)),ae_restrict_of_ae (h f),
    ae_restrict_of_ae (SpatialCut.apply D.measurable f),ae_restrict_mem D.measurable]
    with x l r i j k v
  rw [l,r,i,j,k,indicator_of_mem v]

theorem multiplier {t : ℕ → E → ℂ} (m : ∀ i, Acts (A i) (t i)) (h : Spatial b A)
    (w : Poly b B) (o : Spatial b (fun _ => cut D.region))
    (d : ∀ {f}, Regular b f → Rapid b (fun i =>
      B i (modulate (a i) (f i)) - modulate (a i) (A i (f i)))) :
    Models b (fun i => frame D (a i)) (fun i => compress D (B i)) A := by
  refine ⟨w.le (Eventually.of_forall fun _ => size D _),PacketModel.Preserves.spatial h,
    fun {f} g => ?_⟩
  refine (d (g.spatial o)).le (Eventually.of_forall fun i => ?_)
  rw [compress,comp_apply,comp_apply,PacketFrame.restore,← identity D _ _ (m i)]
  change ‖ZeroExtension.restrict volume D.region _ - ZeroExtension.restrict volume D.region _‖ ≤ _
  rw [← map_sub]
  exact (ZeroExtension.restrict_bound _ _ _).trans (one_mul _).le

theorem frequency_projection (Γ : ℕ → Window E)
    (o : Spatial b (fun _ => cut D.region)) (v : ∀ i, MeasurableSet (V i))
    (d : BandError.Close b (fun i => moved (occupied (Γ i)) (a i)) V) :
    Models b (fun i => frame D (a i)) (fun i => projection D (Γ i))
      (fun i => band (V i)*cut D.region) := by
  refine ⟨(Rates.Poly.constant b (1:ℝ)).of_le (Eventually.of_forall
    fun _ => PacketFrame.projection_bound D _),
    Preserves.mul (Preserves.band b v) (Preserves.spatial o),fun {f} g => ?_⟩
  refine (BandError.rapid (g.spatial o) (fun i => FrequencyCut.measurable
    (AngularBand.measurable (Γ i)) (a i)) v d).le (Eventually.of_forall fun i => ?_)
  rw [PacketFrame.fourier_cut,← map_sub]
  exact PacketFrame.norm _ _ _

theorem label (X : ℕ → Window E) (a : ℕ → E)
    (o : Spatial b (fun i => cut (X i).region)) :
    Models b (fun i => frame D (a i)) (fun i => mask D (X i)) (fun i => cut (X i).region) :=
  PacketModel.exact_model
    ((Rates.Poly.constant b (1:ℝ)).of_le (Eventually.of_forall fun i =>
      SpatialMask.bound D (X i))) (Preserves.spatial o)
    (fun _ _ => PacketFrame.label _ _ _ _)

end Continuum.FrameModel
