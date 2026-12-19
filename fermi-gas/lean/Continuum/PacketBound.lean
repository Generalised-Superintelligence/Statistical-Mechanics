module

public import Continuum.PlaneShell

/-!
# Bounds obtained by testing a spatial operator on plane waves
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.RowOperator (Family)
open Continuum.HilbertRows (Rows)
open Continuum.FourierRows (wave phase)
open Continuum.FourierTrace (transform)
open Continuum.Band (Window Dom kernel)
open Continuum.CompressionPair (pull push)
open Continuum.SpatialMask (mask)
open Continuum.PhaseModulation (shift)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec weightOf)
open Continuum.DressedProjection (Solves Separates)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WindowHessian (current overlap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.PlaneRows (fourier plane projection radius expectation)
open Continuum.ShiftedBand (mode Shell)
open Metric
open Continuum.PlaneShell (Covers skin)
namespace Continuum.PacketBound

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D Γ : Window E} {T S U : Dom D →L[ℂ] Dom D}
variable {A B m : ℝ} {v : Finset E}

def Small (T : Dom D →L[ℂ] Dom D) (m : ℝ) := ∀ p : E, ‖T (plane D p)‖ ≤ m

def budget (D : Window E) (v : Finset E) := 2*(radius D*skin v)

theorem positive (D : Window E) (v : Finset E) : 0 ≤ budget D v := by
  have h := PlaneShell.skin_nonneg v
  unfold budget radius
  positivity

theorem nonneg (h : Small T m) : 0 ≤ m := (norm_nonneg _).trans (h 0)

theorem left (h : Small T m) (k : ‖S‖ ≤ A) : Small (S*T) (A*m) := by
  intro p
  exact (S.le_opNorm _).trans (mul_le_mul k (h p) (norm_nonneg _) ((norm_nonneg _).trans k))

theorem mode_right (h : Small T m) (a : E) : Small (T*mode D a) m := by
  intro p
  change ‖T (mode D a (plane D p))‖ ≤ m
  rw [PlaneExpectation.translate]
  exact h _

theorem mode_left (h : Small T m) (a : E) : Small (mode D a*T) m := by
  have e := left h (show ‖mode D a‖ ≤ 1 from PhaseModulation.bound _ _)
  rwa [one_mul] at e

theorem shell (h : Small T m) (w : Covers Γ v) {a : E} (p : ‖a‖ ≤ 1) :
    ‖defect (expectation D Γ) (mode D a) T‖ ≤ budget D v * m := by
  have d (Δ : Window E) (k : Δ.region ⊆ Shell Γ a) :
      ‖expectation D Δ (mode D a*T)‖ ≤ radius D*m*skin v := by
    have e (x : E) : ‖⟪plane D x,(mode D a*T) (plane D x)⟫_ℂ‖ ≤ radius D*m := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [PlaneRows.length]
      exact mul_le_mul_of_nonneg_left (mode_left h _ _) (Real.sqrt_nonneg _)
    refine (norm_setIntegral_le_of_norm_le_const (Band.finite Δ) (fun x _ => e x)).trans ?_
    exact mul_le_mul_of_nonneg_left (PlaneShell.volume_bound w p k)
      (mul_nonneg (Real.sqrt_nonneg _) (nonneg h))
  rw [defect,PlaneShell.translation,PlaneShell.difference,budget]
  refine (norm_sub_le _ _).trans ((add_le_add (d _ subset_union_left)
    (d _ subset_union_right)).trans ?_)
  exact le_of_eq (by ring)

theorem product (S U T : Dom D →L[ℂ] Dom D) (Γ : Window E) :
    defect (expectation D Γ) (S*U) T = defect (expectation D Γ) S (U*T) +
      defect (expectation D Γ) U (T*S) := by
  simp only [defect,mul_assoc]
  abel

theorem multiples (h : Small T m) (w : Covers Γ v) {a : E} (p : ‖a‖ ≤ 1) (n : ℕ) :
    ‖defect (expectation D Γ) (mode D (n • a)) T‖ ≤ n * (budget D v*m) := by
  induction n generalizing T with
  | zero =>
    rw [UnitShell.times,pow_zero,defect,one_mul,mul_one,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [succ_nsmul,UnitShell.plus]
    change ‖defect _ (mode D (n • a)*mode D a) _‖ ≤ _
    rw [product,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (ih (mode_left h a)) (shell (mode_right h _) w p))

theorem shift (h : Small T m) (w : Covers Γ v) (a : E) :
    ‖defect (expectation D Γ) (mode D a) T‖ ≤ (1+‖a‖)*(budget D v*m) := by
  let n := ⌊‖a‖⌋₊ + 1
  have j : (n:ℝ) = ↑⌊‖a‖⌋₊ + (1:ℝ) := by simp [n]
  have l : ‖a‖ < n := by rw [j]; exact Nat.lt_floor_add_one _
  have z : 0 < (n:ℝ) := lt_of_le_of_lt (norm_nonneg a) l
  let b := (n:ℝ)⁻¹ • a
  have t : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ z,mul_one]
    exact l.le
  have e : n • b = a := by
    unfold b
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ z.ne']
  have r := multiples h w t n
  rw [e] at r
  refine r.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (positive D v) (nonneg h)))
  rw [j,add_comm 1]
  exact add_le_add_left (Nat.floor_le (norm_nonneg _)) _

end Continuum.PacketBound
