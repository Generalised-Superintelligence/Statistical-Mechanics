module

public import Continuum.ThresholdBand

/-!
# The crossover integral for a general law of thresholds

A fixed law enters only through the squared characteristic function.
The rate in the spectral multiplier is the momentum width divided by
the local speed of the regular defining function.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.CosineLaw
open Continuum.Directions Continuum.WarmComparison Continuum.ReferenceMoment
open Continuum.ThresholdSpectrum Continuum.ThresholdOverlap
open Continuum.ThermalRays Continuum.ThresholdBand
namespace Continuum.ThresholdRays

def Decay (m : Measure ℝ) := ∃ B : ℝ, 0 ≤ B ∧ ∀ t, window m t * |t| ≤ B

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]
  (σ : Measure X) [IsFiniteMeasure σ] (S : SinhWindow.Surface X E)
  {m : Measure ℝ} [IsProbabilityMeasure m] {δ L : ℝ}

def data (w : Decay m) (p : 0 < δ) : Data X E where
  direction := S.normal
  normal := S.meas
  norm := S.unit
  weight z := window m (δ/S.speed z.1*z.2)
  meas := by
    have v := S.valid
    exact (ThresholdSpectrum.measurable m).comp (show Measurable
      (fun z : X × ℝ => δ/S.speed z.1*z.2) by fun_prop)
  range _ := valid m _
  decay := by
    obtain ⟨V,h⟩ := S.bounded
    obtain ⟨B,b,e⟩ := w
    refine ⟨B*V/δ,fun ⟨u,t⟩ => ?_⟩
    have r := div_pos p (S.positive u)
    have v := e (δ/S.speed u*t)
    rw [abs_mul,abs_of_pos r,mul_left_comm] at v
    apply le_trans ((le_div_iff₀' r).mpr v)
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h u) b) p.le

def adjustment (m : Measure ℝ) (D V : E → ℝ) (r : ℝ) :=
  ∫ x, ∫ t : ℝ, window m (r/S.speed x*t) *
    (D (t • S.normal x) - V (t • S.normal x)) / (π*t^2) ∂volume ∂σ

omit [FiniteDimensional ℝ E] in
theorem local_model (w : Decay m) (p : 0 < δ) (y : E) :
    RayReference.model (rays σ (data S w p)) y = ∫ x, normal m δ S y x ∂σ :=
  RayFormula.transform σ (data S w p) y

variable {ν : Measure E} {τ : Measure (Sphere E)} [IsFiniteMeasure ν] [IsFiniteMeasure τ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure ν] [IsFiniteMeasure τ] in
theorem rescale (w : Decay m) (p : 0 < δ) (l : 0 < L) (u : X) :
    RayFormula.action (data S w p) (MomentLimit.error ν τ L) u =
      ∫ t : ℝ, window m (L*δ/S.speed u*t) *
        (deficit ν (t • S.normal u) - width τ (t • S.normal u)) / (π*t^2) := by
  let g := fun t : ℝ => window m (δ/S.speed u*t) *
    MomentLimit.error ν τ L (t • S.normal u) / (π*t^2)
  have h : (∫ t, g t) = ∫ t, L*g (L*t) := by
    rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr l),
      mul_inv_cancel_left₀ l.ne']
  change (∫ t, g t) = _
  rw [h]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only [g,MomentLimit.error]
  rw [show δ/S.speed u*(L*t) = L*δ/S.speed u*t by ring,← smul_smul,
    inv_smul_smul₀ l.ne',scale τ _ l.le,← mul_sub,mul_pow]
  by_cases q : t = 0
  · simp [q]
  field_simp

omit [FiniteDimensional ℝ E] in
theorem correction (w : Decay m) {M : ℝ} (n : Models ν τ M) (p : 0 < δ) (l : 0 < L) :
    ThermalPair.correction (rays σ (data S w p)) ν τ L =
      adjustment σ S m (deficit ν) (width τ) (L*δ) := by
  rw [RayFormula.formula σ _ n l,adjustment]
  exact integral_congr_ae (ae_of_all _ (rescale S w p l))

end Continuum.ThresholdRays
