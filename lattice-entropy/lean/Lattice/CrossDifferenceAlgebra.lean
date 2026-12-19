module

public import Lattice.CrossDifferenceIntegral

/-!
# Cancellation of the regularized variance slices
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped Classical RealInnerProductSpace
open Continuum.Directions Continuum.Cosine Continuum.SinhWindow
namespace Lattice.CrossDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ] (s : Surface X E)
variable {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure τ] in
theorem width_abs_scale (t : ℝ) (x : E) : width τ (t • x) = |t| * width τ x := by
  simp only [width,real_inner_smul_right,abs_mul,integral_const_mul]

omit [FiniteDimensional ℝ E] in
theorem width_normal_integrable : Integrable (fun u => width τ (s.normal u)) σ := by
  apply Continuum.Cosine.bounded ((width_continuous τ).measurable.comp s.meas)
  intro u
  change |width τ (s.normal u)| ≤ _
  simpa only [s.unit,mul_one] using width_bound (τ := τ) (s.normal u)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure τ] [InnerProductSpace ℝ E] in
theorem rate_ratio (r b : ℝ) (hr : 0 < r) (u : X) :
    rate s b u / rate s r u = b/r := by
  unfold rate
  field_simp [pi_ne_zero,(s.positive u).ne',hr.ne']

def regularized (s : Surface X E) (D : E → ℝ) (r : ℝ) (u : X) (t : ℝ) : ℝ :=
  (1/t^2 - kernel (rate s r u) t)*D (t • s.normal u)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure τ] in
/-- On each line the difference of the two regularized contributions
is exactly the negative difference of the width kernel. -/
theorem line_cancel (D : E → ℝ) (r b : ℝ) (u : X)
    (iAr : Integrable (slice s D (width τ) r u))
    (iAb : Integrable (slice s D (width τ) b u))
    (iPr : Integrable (regularized s D r u))
    (iPb : Integrable (regularized s D b u)) :
    ((∫ t, slice s D (width τ) r u t) - ∫ t, slice s D (width τ) b u t) +
      ((∫ t, regularized s D r u t) - ∫ t, regularized s D b u t) =
        -(width τ (s.normal u)) *
          (∫ t : ℝ, (kernel (rate s r u) t-kernel (rate s b u) t)*|t|) := by
  have ia : Integrable (fun t => slice s D (width τ) r u t - slice s D (width τ) b u t) := iAr.sub iAb
  have ip : Integrable (fun t => regularized s D r u t - regularized s D b u t) := iPr.sub iPb
  rw [← integral_sub iAr iAb,← integral_sub iPr iPb,← integral_add ia ip,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    simp only [slice,regularized,width_abs_scale]
    ring

end Lattice.CrossDifference
