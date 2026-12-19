module

public import Continuum.ExcessApproximation

/-!
# Counting small eigenvalues in a growing cylinder and on every chord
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
namespace Continuum.CylinderMoment

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {q ε C : ℝ} {P Q : Polynomial ℝ} {y : Plane n}

variable (I : Window ℝ) (A : Window (Plane n))

omit [FiniteDimensional ℝ E] in
theorem shift (x : E) (a : Plane n) :
    split b (x - (split b).symm (0,a)) = ((split b x).1,(split b x).2 - a) := by
  have t := SectionCoordinates.add b (x - (split b).symm (0,a)) ((split b).symm (0,a))
  rw [sub_add_cancel,MeasurableEquiv.apply_symm_apply] at t
  rw [eq_sub_of_add_eq t.symm]
  ext <;> simp

theorem uniform (u : q ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r →
      moment (product b I (scale A r)) (reference E) q ≤ M*r^n := by
  obtain ⟨C,c,h⟩ := PatchCover.chart (PowerEnvelope.chart A)
  rw [show Module.finrank ℝ (Plane n) = n by simp [Plane]] at h
  let U := product b I (tile (Plane n))
  have z := PowerEnvelope.nonneg U (reference E) q
  refine ⟨C * moment U (reference E) q,mul_nonneg c z,?_⟩
  intro r p
  obtain ⟨v,w,k⟩ := h r p
  let D := product b I (scale A r)
  have x : FermiCover.Covers U.region D.region (fun i : v => (split b).symm (0,i.val)) := by
    intro x e
    change (split b x).1 ∈ I.region ∧ (split b x).2 ∈ r • A.region at e
    obtain ⟨y,i,j⟩ := e.2
    obtain ⟨a,t,l⟩ := k y i
    refine ⟨⟨a,t⟩,?_⟩
    change split b (x - (split b).symm (0,a)) ∈ I.region ×ˢ (tile (Plane n)).region
    rw [shift b]
    refine ⟨e.1,mem_closedBall.mpr ?_⟩
    rw [dist_zero_right,← dist_eq_norm,← j]
    exact l.trans (by norm_num)
  refine (FermiCover.bound D.measurable D.bounded (reference E).measurable (reference E).bounded
    U.measurable U.bounded (data _ _) (data _ _) x u.1 u.2).trans ?_
  rw [Fintype.card_coe,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right w z

theorem chord (u : q ∈ Ioo (0:ℝ) 1) (y : Plane n) :
    moment I (band y) q ≤ moment I (reference ℝ) q := by
  rw [PowerEnvelope.exchange _ _ u.1,PowerEnvelope.exchange I (reference ℝ) u.1]
  exact PowerEnvelope.mono _ u (BallChord.included y)

theorem nonneg : 0 ≤ mass A := by
  unfold mass unitMass
  positivity

end Continuum.CylinderMoment
