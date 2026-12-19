module

public import Continuum.PolynomialFibre

/-!
# From the ball in any dimension to the one-dimensional interval
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.Band (Window Dom data finite)
open Continuum.ScaledMixed (scale)
open Continuum.SectionCoordinates (Plane split preserves)
open Continuum.Cylinder (product interval base)
open Continuum.RoundWindow (reference)
open Continuum.BallChord (band radius)
open Continuum.IntervalExcess (line)
open Continuum.UniversalExcess (scalar)
open Continuum.CountKernel (unitMass)
open Continuum.PowerEnvelope (moment)
open Continuum.TraceExcess (weight value)
open Continuum.VarianceResolvent (variance)
open Continuum.Renyi (entropy)
open Continuum.FibreMoment (mass)
open Continuum.ExcessApproximation (evaluate balanced)
open Continuum.UnitShell (tile)
open Continuum.PolynomialFibre (cell total sample)
open Continuum.ChordAverage (mean TangentialLimit)
namespace Continuum.BallCalibration

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {q ε C : ℝ} {P Q : Polynomial ℝ} {y : Plane n}

variable (A : Window (Plane n))

def target (α L : ℝ) (y : Plane n) := line α (L * radius y) * mass A

def cost (A : Window (Plane n)) (L q : ℝ) :=
  volume.real (reference (Plane n)).region * (moment (interval L) (reference ℝ) q * mass A)

theorem nonneg (L q : ℝ) : 0 ≤ cost A L q :=
  mul_nonneg measureReal_nonneg (mul_nonneg (PowerEnvelope.nonneg _ _ _) (CylinderMoment.nonneg A))

theorem integrable (p : 0 < α) (L : ℝ) :
    IntegrableOn (target A α L) (reference (Plane n)).region := by
  obtain ⟨K,k,d⟩ := IntervalExcess.bounded p
  refine IntegrableOn.of_bound (finite (reference (Plane n)))
    (((IntervalExcess.continuous p).comp
      (continuous_const.mul BallChord.continuous)).mul continuous_const).aestronglyMeasurable
    (K*mass A) (ae_of_all _ fun y => ?_)
  rw [target,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (CylinderMoment.nonneg A)]
  exact mul_le_mul_of_nonneg_right (d _) (CylinderMoment.nonneg A)

theorem integral (α L : ℝ) :
    (∫ y in (reference (Plane n)).region, target A α L y) = volume.real A.region * mean α n L := by
  unfold target mean mass
  rw [integral_mul_const]
  ring

include b in
theorem error (p : 0 < α) (L : ℝ) (u : q ∈ Ioo (0:ℝ) 1) (e : 0 < ε)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |balanced α x - x*P.eval x| ≤ ε*x^q) :
    ‖volume.real A.region * mean α n L - total (interval L) A P‖ ≤ ε * cost A L q := by
  rw [← integral A,total,← integral_sub (integrable A p L) (PolynomialFibre.integrable b _ _ _)]
  let K := ε * moment (interval L) (reference ℝ) q * mass A
  refine (norm_integral_le_of_norm_le (integrableOn_const (C:=K) (finite (reference (Plane n))).ne)
    ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (reference (Plane n)).measurable] with y j
    rw [target,cell,← IntervalExcess.chord p L j,← sub_mul,norm_mul,
      Real.norm_of_nonneg (CylinderMoment.nonneg A)]
    exact mul_le_mul_of_nonneg_right ((ExcessApproximation.comparison _ _ p u.1 h).trans
      (mul_le_mul_of_nonneg_left (CylinderMoment.chord _ u y) e.le)) (CylinderMoment.nonneg A)
  rw [setIntegral_const,smul_eq_mul,cost]
  unfold K
  ring

theorem law (p : 0 < α) : TangentialLimit b α := by
  intro L _ A
  obtain ⟨q,u,a⟩ := ExcessApproximation.approximate p
  obtain ⟨M,k,h⟩ := CylinderMoment.uniform b (interval L) A u
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let δ := ε / (2 * (M+cost A L q+1))
  have c := nonneg A L q
  have d : 0 < δ := by unfold δ;positivity
  have z : δ*M + ε/2 + δ*cost A L q < ε := by
    have w : δ * (2 * (M+cost A L q+1)) = ε :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [d,w]
  obtain ⟨P,j⟩ := a δ d
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Metric.tendsto_nhds.mp (PolynomialFibre.limit b (interval L) A P) _ (half_pos e)] with r i t
  refine lt_of_le_of_lt (dist_triangle4 _ (sample b (interval L) A P r)
    (total (interval L) A P) _) (lt_of_le_of_lt ?_ z)
  refine add_le_add (add_le_add ?_ t.le) ?_
  · rw [dist_eq_norm]
    exact PolynomialFibre.cylinder_error b _ _ p u d j h i
  rw [dist_comm,dist_eq_norm]
  exact error b A p L u d j

include b in
theorem scalar_eq (p : 0 < α) :
    scalar E α n = unitMass (Plane n) * IntervalExcess.constant α :=
  ChordAverage.reduce b p (law b p)

end Continuum.BallCalibration
