module

public import Lattice.PulseNormal

/-!
# A common majorant for all directions and all positive temperatures
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
open scoped RealInnerProductSpace Lattice.Symbol Lattice.Angular ENNReal
open UnitAddTorus
open Lattice.LevelChart (Coordinates lift)
open Lattice.ThresholdVariance (shift)
open Continuum.ThresholdBand (slope Chart)
open Continuum.Directions (Sphere)
open Lattice.PulseBand (sample scaled tails bounded)
open Lattice.PulseSlice (line major norm_scale slope_scale)
open Lattice.PulseTangent (linear shrink)
open Continuum.Directions (width unit)
open Lattice.LevelCold (normals)
open Lattice.Cooling (occupation)
namespace Lattice.PulseRay

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}
variable (a : Coordinates g)
variable {τ : Measure (Sphere (EuclideanSpace ℝ d))}

def piece (g : UnitAddTorus d → ℝ) (F : ℝ → ℝ → ℝ) (T : ℝ)
    (y : Sphere (EuclideanSpace ℝ d)) (z : ℝ) :=
  scaled g F T (z • (y:EuclideanSpace ℝ d))/z^2

def ray (g : UnitAddTorus d → ℝ) (F : ℝ → ℝ → ℝ) (T : ℝ)
    (y : Sphere (EuclideanSpace ℝ d)) := ∫ z, piece g F T y z

theorem measurable (mg : Measurable g) (h : Model F 0 q K) (T : ℝ) :
    Measurable (fun r : Sphere (EuclideanSpace ℝ d) × ℝ => piece g F T r.1 r.2) := by
  let Y := Sphere (EuclideanSpace ℝ d)
  let W := UnitAddTorus d
  have c : Continuous (fun r : (Y × ℝ) × W =>
      r.2+Angular.rotate (T • (r.1.2 • (r.1.1 : EuclideanSpace ℝ d)))) := by
    apply continuous_snd.add
    apply WarmBoundary.continuous_rotate.comp
    fun_prop
  have u := h.cont.measurable.comp
    (((mg.comp (measurable_snd (α := Y × ℝ))).div_const T).prodMk
      ((mg.comp c.measurable).div_const T))
  have z := u.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure W))
  exact (z.measurable.div_const T).div (measurable_snd.pow_const 2)

theorem ray_measurable (mg : Measurable g) (h : Model F 0 q K) (T : ℝ) :
    Measurable (ray g F T) :=
  (measurable mg h T).stronglyMeasurable.integral_prod_right'.measurable

include a in
theorem bound (h : Model F 0 q K) (ht : 0 < T) (m : 0 ≤ M)
    (l : ∀ y z, |g z - shift g y z| ≤ M*‖y‖) (y : Sphere (EuclideanSpace ℝ d)) (z : ℝ) :
    ‖piece g F T y z‖ ≤ majorant (2*K*PulseBand.price a q) M z := by
  have k := h.nonneg
  have p := PulseBand.price_nonneg a h.pos
  rw [Real.norm_eq_abs,piece]
  apply dominate (by positivity) m (PulseBand.uniform a h ht _)
  intro hz
  have e : ‖z • (y:EuclideanSpace ℝ d)‖ = |z| := by rw [norm_smul,unit,mul_one,Real.norm_eq_abs]
  refine (PulseBand.quadratic a h ht l (by rwa [e])).trans ?_
  rw [e,mul_pow,sq_abs]
  have j := mul_nonneg (mul_nonneg k p) (mul_nonneg (sq_nonneg M) (sq_nonneg z))
  linarith only [j]

theorem limit (h : Model F 0 q K) (m : 0 ≤ M)
    (l : ∀ y z, |g z - shift g y z| ≤ M*‖y‖) (y : Sphere (EuclideanSpace ℝ d)) :
    Tendsto (fun T => ray g F T y) (𝓝[>] 0)
      (𝓝 ((4*total F 0)*width (normals a.σ a.S) (y:EuclideanSpace ℝ d))) := by
  have b : 0 ≤ a.K := by linarith [a.lower]
  rw [← PulseNormal.integrate a.haarChart b h y]
  apply tendsto_integral_filter_of_dominated_convergence
    (majorant (2*K*PulseBand.price a q) M)
  · exact .of_forall fun T => ((measurable a.haarChart.regular h T).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with T ht
    exact ae_of_all _ (bound a h ht m l y)
  · exact PulseIntegral.majorant_integrable ..
  · exact ae_of_all _ fun z => (PulseExterior.limit a.haarChart b h
      (z • (y:EuclideanSpace ℝ d))).div_const _

theorem ray_bound (h : Model F 0 q K) (ht : 0 < T) (m : 0 ≤ M)
    (l : ∀ y z, |g z - shift g y z| ≤ M*‖y‖) (y : Sphere (EuclideanSpace ℝ d)) :
    ‖ray g F T y‖ ≤ ∫ z, majorant (2*K*PulseBand.price a q) M z := by
  exact norm_integral_le_of_norm_le (PulseIntegral.majorant_integrable ..)
    (ae_of_all _ (bound a h ht m l y))

def average (τ : Measure (Sphere (EuclideanSpace ℝ d))) (g : UnitAddTorus d → ℝ)
    (F : ℝ → ℝ → ℝ) (T : ℝ) := (∫ y, ray g F T y ∂τ)/(4*π)

variable [IsFiniteMeasure τ]

theorem area (h : Model F 0 q K) (hg : ContDiff ℝ ∞ (lift g)) :
    Tendsto (average τ g F) (𝓝[>] 0)
      (𝓝 (total F 0 * Continuum.GeometricExpansion.leading
        (normals a.σ a.S) ((2:ℝ≥0∞)⁻¹ • τ))) := by
  obtain ⟨M,p,l⟩ := PulseBand.translate hg
  have m : 0 ≤ M := by linarith
  have u : Tendsto (fun T => ∫ y, ray g F T y ∂τ) (𝓝[>] 0)
      (𝓝 (∫ y, (4*total F 0)*width (normals a.σ a.S) (y:EuclideanSpace ℝ d) ∂τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∫ z, majorant (2*K*PulseBand.price a q) M z)
      (.of_forall fun T => (ray_measurable a.haarChart.regular h T).aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ (limit a h m l))
    filter_upwards [eventually_mem_nhdsWithin] with T ht
    exact ae_of_all _ (ray_bound a h ht m l)
  rw [integral_const_mul] at u
  let _ : IsFiniteMeasure ((2:ℝ≥0∞)⁻¹ • τ) :=
    ⟨by rw [smul_apply,smul_eq_mul];finiteness⟩
  rw [Continuum.GeometricExpansion.leading,Continuum.AngleTerm.symmetry,
    Continuum.CauchyPair.factor,Continuum.CauchyPair.slope,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  convert u.div_const (4*π) using 2
  · rfl
  · ring

#print axioms area

end Lattice.PulseRay
