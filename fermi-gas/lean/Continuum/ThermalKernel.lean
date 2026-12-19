module

public import Continuum.SinhWindow

/-!
# Rescaling the thermal correction

The direction integral runs over the entire real line. Positive
and negative rays have equal weight. Unlike the first moment,
the correction depends on size and temperature only via LT.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison Continuum.ReferenceMoment
open Continuum.ThermalRays Continuum.RayReference
open Continuum.SinhWindow
namespace Continuum.ThermalKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]
variable (σ : Measure X) [IsFiniteMeasure σ] (s : Surface X E) {T L : ℝ}

def adjustment (D V : E → ℝ) (r : ℝ) :=
  ∫ u, π⁻¹ * ∫ t : ℝ, kernel (rate s r u) t *
    (D (t • s.normal u) - V (t • s.normal u)) ∂volume ∂σ

def localModel (T : ℝ) (y : E) :=
  ∫ u, RayFormula.gap (fun t => weight (rate s T u * t)) ⟪s.normal u,y⟫ ∂σ

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem rescale (u : X) (r t : ℝ) :
    kernel (rate s (r*T) u) t = r^2 * kernel (rate s T u) (r*t) := by
  have w : rate s (r*T) u = r * rate s T u := by unfold rate; ring
  rw [w,kernel,kernel,mul_assoc r (rate s T u) t,
    mul_left_comm r (rate s T u) t,mul_div_assoc,mul_pow]

variable {ν : Measure E} {τ : Measure (Sphere E)} [IsFiniteMeasure ν] [IsFiniteMeasure τ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure ν] [IsFiniteMeasure τ] in
theorem change (p : 0 < T) (l : 0 < L) (u : X) :
    RayFormula.action (data s p) (MomentLimit.error ν τ L) u =
      π⁻¹ * ∫ t : ℝ, kernel (rate s (L*T) u) t *
        (deficit ν (t • s.normal u) - width τ (t • s.normal u)) := by
  let g := fun t : ℝ => weight (rate s T u * t) *
    MomentLimit.error ν τ L (t • s.normal u) / (π*t^2)
  have h : (∫ t, g t) = ∫ t, L*g (L*t) := by
    rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr l),
      mul_inv_cancel_left₀ l.ne']
  change (∫ t, g t) = _
  rw [h,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only [g,MomentLimit.error]
  rw [mul_div_right_comm,SinhWindow.identity,rescale,
    ← smul_smul,inv_smul_smul₀ l.ne',scale τ _ l.le]
  ring

omit [FiniteDimensional ℝ E] in
theorem model_eq (p : 0 < T) (y : E) :
    RayReference.model (rays σ (data s p)) y = localModel σ s T y :=
  RayFormula.transform σ (data s p) y

omit [FiniteDimensional ℝ E] in
theorem correction {M : ℝ} (n : Models ν τ M) (p : 0 < T) (l : 0 < L) :
    ThermalPair.correction (rays σ (data s p)) ν τ L =
      adjustment σ s (deficit ν) (width τ) (L*T) := by
  rw [RayFormula.formula σ _ n l,adjustment]
  exact integral_congr_ae (ae_of_all _ (change s p l))

end Continuum.ThermalKernel
