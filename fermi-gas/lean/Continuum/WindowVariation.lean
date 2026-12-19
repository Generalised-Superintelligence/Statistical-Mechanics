module

public import Continuum.ResponseNorm

/-!
# Uniform translation estimates for indicators of bounded windows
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
namespace Continuum.WindowVariation

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {z u v : ℝ}

def vector (D : Window E) : Full E :=
  indicatorConstLp 2 D.measurable (Band.finite D).ne (1:ℂ)

def Variation (D : Window E) (M : ℝ) : Prop :=
  ∀ a : E, ‖translate a (vector D) - vector D‖^2 ≤ M*‖a‖

theorem value (D : Window E) : vector D =ᵐ[volume] mark D.region :=
  indicatorConstLp_coeFn

theorem integral (D : Window E) (a : E) :
    ‖translate a (vector D) - vector D‖^2 =
      ∫ x, ‖mark D.region (x+a)-mark D.region x‖ := by
  rw [← HilbertRows.square]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (translate a (vector D)) (vector D),WholeSpace.slide a (vector D),
    value D,(measurePreserving_add_right volume a).quasiMeasurePreserving.ae (value D)]
    with x h k l q
  rw [h,Pi.sub_apply,k,l,q]
  by_cases e : x ∈ D.region <;> by_cases d : x+a ∈ D.region <;> simp [mark,e,d]

theorem size (D : Window E) : ‖vector D‖^2 = volume.real D.region := by
  rw [← HilbertRows.square]
  have t : (∫ x, ‖vector D x‖^2) = ∫ x, D.region.indicator (fun _ => (1:ℝ)) x := by
    apply integral_congr_ae
    filter_upwards [value D] with x e
    by_cases h : x ∈ D.region <;> simp [e,mark,h]
  rw [t,integral_indicator D.measurable,setIntegral_const,smul_eq_mul,mul_one]

theorem compare (h : X.region ⊆ D.region) : ‖vector X‖ ≤ ‖vector D‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [size,size]
  exact measureReal_mono h (Band.finite D).ne

theorem fourier_bound (D : Window E) :
    ∀ᵐ ξ ∂volume, ‖(𝓕 (vector D) : Full E) ξ‖ ≤ ‖vector D‖ * ‖vector D‖ := by
  have d : vector D =ᵐ[volume] fun x => vector D x * vector D x := by
    filter_upwards [value D] with x e
    by_cases l : x ∈ D.region <;> simp [mark,e,l]
  filter_upwards [FourierMotion.representative d (BandProduct.integrable _ _)] with ξ t
  rw [t]
  exact BandProduct.value _ _ _

variable {b : Scale} {M : ℝ} {W : ℕ → Window E}

theorem regular (b : Scale) (d : ∀ i, (W i).region ⊆ D.region)
    (h : ∀ i, Variation (W i) M) : Regular b (fun i => vector (W i)) := by
  have g := (Rates.Poly.constant b (vector D)).le (u := fun i => vector (W i))
    (Eventually.of_forall fun i => compare (d i))
  refine ⟨⟨g,?_⟩,_,g.norm.mul g.norm,fun i => fourier_bound _⟩
  intro a w
  have t := w.norm.left (Rates.Poly.constant b M)
  have p (i : ℕ) := h i (a i)
  refine (t.sqrt (Eventually.of_forall fun i => (sq_nonneg _).trans (p i))).of_le
    (Eventually.of_forall fun i => ?_)
  exact Real.le_sqrt_of_sq_le (p i)

theorem spatial (h : Movable b (fun i => vector (W i))) :
    Spatial b (fun i => cut (W i).region) := by
  refine ⟨(Rates.Poly.constant b (1:ℝ)).of_le (Eventually.of_forall
    fun _ => SpatialCut.bound (Window.measurable _)),_,_,Rates.Poly.constant b (0:ℂ),h,?_⟩
  intro i
  refine Multipliers.congr (SpatialCut.acts (W i).measurable) ?_
  filter_upwards [value (W i)] with x e
  rw [zero_add,e]

theorem origin (b : Scale) (h : Variation D M) :
    Regular b (fun _ => PacketFrame.origin D) := by
  have e : PacketFrame.origin D = (↑(Real.sqrt (unitMass E)) : ℂ) • vector D := by
    apply Lp.ext
    filter_upwards [PacketFrame.amplitude D,Lp.coeFn_smul (↑(Real.sqrt (unitMass E)) : ℂ)
      (vector D),value D] with x t k l
    rw [t,k,Pi.smul_apply,l]
    by_cases j : x ∈ D.region <;> simp [j,mark]
  rw [e]
  exact (regular (W := fun _ => D) b (fun _ => Set.Subset.rfl) (fun _ => h)).smul
    (Rates.Poly.constant _ _)

end Continuum.WindowVariation
