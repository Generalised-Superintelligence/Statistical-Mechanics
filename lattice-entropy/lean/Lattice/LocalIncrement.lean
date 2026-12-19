module

public import Lattice.ThermalVariance
public import Continuum.ThermalKernel

/-!
# A criterion in terms of the occupation itself

The half mean square increment is the cosine deficit of the
discrete spectrum. It suffices to compare it with the normal
line model on any fixed ball about the origin.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular Lattice.Wrapped Lattice.Momentum
open Continuum.Directions Continuum.GeometricExpansion
open Continuum.WarmComparison Continuum.ReferenceMoment Continuum.ThermalPair
open Continuum.ThermalRays Continuum.SinhWindow Continuum.ThermalKernel
namespace Lattice.LocalIncrement

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)) {K T R : ℝ}

def increment (a : UnitAddTorus d → ℝ) (y : EuclideanSpace ℝ d) :=
  (∫ t, (a t - a (t+rotate y))^2) / 2

theorem identity (ha : Occupation a) (y : EuclideanSpace ℝ d) :
    deficit (spectrum a) y = increment a y := by
  have b := Angular.valid ha (rotate y)
  have u : Integrable (fun t => a t * a (t+rotate y)) :=
    ha.integral.mul_bdd (c := 1) b.meas.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.bounds (t+rotate y)).1]; exact (b.bounds t).2)
  have v : Integrable (fun t => a (t+rotate y)^2) := b.square
  have w : ∀ t, (a t - a (t+rotate y))^2 =
      a t^2 + a (t+rotate y)^2 - 2*(a t * a (t+rotate y)) := fun _ => by ring
  rw [deficit_formula ha,increment]
  have c : Integrable (fun t => a t^2+a (t+rotate y)^2) := ha.square.add v
  simp only [w]
  rw [integral_sub c (u.const_mul 2),integral_add ha.square v,
    integral_const_mul,integral_add_right_eq_self (fun t => a t^2) (rotate y)]
  ring

theorem mass (ha : Occupation a) : (spectrum a).real univ ≤ 1 := by
  let _ := Atoms.finite ha
  have w := Atoms.evaluate ha (f := fun _ => 1) continuous_const
    (K := 1) (fun _ => (abs_of_pos zero_lt_one).le)
  simp only [integral_const,smul_eq_mul,mul_one,(parseval ha).tsum_eq] at w
  rw [w]
  have v := integral_mono ha.square (integrable_const (1:ℝ)) (fun t =>
    pow_le_one₀ (ha.bounds t).1 (ha.bounds t).2)
  simpa using v

def Local (a : UnitAddTorus d → ℝ) (T K r : ℝ) :=
  ∀ y, ‖y‖ ≤ r → |increment a y - localModel σ s T y| ≤ K*‖y‖^2

def allowance (σ : Measure X) (K r : ℝ) := max K
  (max (max 1 (σ.real univ)) ((2+2*σ.real univ)/r^2 + σ.real univ))

theorem template (ha : Occupation a) (p : 0 < T) {r : ℝ} (u : 0 < r)
    (h : Local σ s a T K r) :
    Template (spectrum a) (rays σ (data s p)) (allowance σ K r) := by
  let _ := Atoms.finite ha
  let q := data s p
  let ρ := rays σ q
  let _ : IsFiniteMeasure ρ := Continuum.ThermalRays.finite σ q
  refine ⟨(mass ha).trans (le_trans (le_max_left ..) (le_trans (le_max_left ..)
    (le_max_right ..))),envelope σ _ (le_trans (le_max_right ..) (le_trans (le_max_left ..)
      (le_max_right ..))),first σ _,fun y => ?_⟩
  rcases le_total ‖y‖ r with l|l
  · rw [identity ha,model_eq]
    exact (h y l).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  have z : |deficit (spectrum a) y - deficit ρ y| ≤ 2+2*σ.real univ := by
    have m : ρ.real univ ≤ σ.real univ := Continuum.ThermalRays.mass σ q
    exact (abs_sub ..).trans ((add_le_add (cap _ _) (cap _ _)).trans
      (by linarith only [m,mass ha]))
  have v := (Continuum.RayReference.ordinary ρ y).trans
    (mul_le_mul_of_nonneg_right (Continuum.ThermalRays.mass σ q) (sq_nonneg _))
  rw [abs_sub_comm] at v
  have g : 2+2*σ.real univ ≤ (2+2*σ.real univ)/r^2*‖y‖^2 :=
    (div_mul_cancel₀ _ (by positivity : r^2 ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le l _) (by positivity))
  refine (abs_sub_le _ (deficit ρ y) _).trans ((add_le_add (z.trans g) v).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (le_max_right ..) (le_max_right ..)) (sq_nonneg _)

end Lattice.LocalIncrement
