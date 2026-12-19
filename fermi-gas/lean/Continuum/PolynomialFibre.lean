module

public import Continuum.CylinderMoment

/-!
# The tangential limit for polynomial observables vanishing at zero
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
namespace Continuum.PolynomialFibre

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {q ε C : ℝ} {P Q : Polynomial ℝ} {y : Plane n}

variable (I : Window ℝ) (A : Window (Plane n))

def cell (P : Polynomial ℝ) (y : Plane n) := evaluate I (band y) P * mass A

def total (P : Polynomial ℝ) := ∫ y in (reference (Plane n)).region, cell I A P y

def sample (P : Polynomial ℝ) (r : ℝ) :=
  evaluate (product b I (scale A r)) (reference E) P / r^n

theorem add (P Q : Polynomial ℝ) (y : Plane n) :
    cell I A (P+Q) y = cell I A P y + cell I A Q y := by
  rw [cell,ExcessApproximation.add,add_mul];rfl

theorem term (m : ℕ) (a : ℝ) (y : Plane n) :
    cell I A (Polynomial.monomial m a) y =
      a * (Band.trace I (band y) (fun x => x^(m+1)) * mass A) := by
  rw [cell,ExcessApproximation.term,mul_assoc]

include b in
theorem integrable (P : Polynomial ℝ) : IntegrableOn (cell I A P) (reference (Plane n)).region := by
  induction P using Polynomial.induction_on' with
  | add P Q u v =>
    refine (u.add v).congr (ae_of_all _ fun y => ?_)
    exact (add I A P Q y).symm
  | monomial m a =>
    refine ((FibreMoment.slices b I A m).const_mul a).congr (ae_of_all _ fun y => ?_)
    exact (term I A m a y).symm

theorem limit (P : Polynomial ℝ) : Tendsto (sample b I A P) atTop (𝓝 (total I A P)) := by
  induction P using Polynomial.induction_on' with
  | add P Q u v =>
    have e : total I A (P+Q) = total I A P + total I A Q := by
      unfold total
      simp_rw [add]
      exact integral_add (integrable b I A P) (integrable b I A Q)
    rw [e]
    exact (u.add v).congr' (Eventually.of_forall fun r => by
      simp only [sample,ExcessApproximation.add,add_div])
  | monomial m a =>
    unfold total
    simp_rw [term,integral_const_mul]
    exact ((FibreMoment.limit b I A m).const_mul a).congr'
      (Eventually.of_forall fun r => by simp only [sample,ExcessApproximation.term,mul_div_assoc])

theorem cylinder_error (p : 0 < α) (u : q ∈ Ioo (0:ℝ) 1) (e : 0 < ε)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |balanced α x - x*P.eval x| ≤ ε*x^q)
    (m : ∀ t : ℝ, 1 ≤ t → moment (product b I (scale A t)) (reference E) q ≤ C*t^n)
    (d : 1 ≤ r) :
    ‖value α (product b I (scale A r)) (reference E) / r^n - sample b I A P r‖ ≤ ε*C := by
  have j : 0 < r := zero_lt_one.trans_le d
  rw [sample,← sub_div,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ r^n),
    div_le_iff₀ (by positivity),mul_assoc]
  exact (ExcessApproximation.comparison _ _ p u.1 h).trans
    (mul_le_mul_of_nonneg_left (m r d) e.le)

end Continuum.PolynomialFibre
