module

public import Continuum.PacketBound

/-!
# An algebra of multipliers controlling the trace error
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
open Continuum.PacketBound (Small budget)
open Continuum.PlaneExpectation (test)
namespace Continuum.PacketProducts

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D Γ : Window E} {T S U : Dom D →L[ℂ] Dom D}
variable {A B m : ℝ} {v : Finset E}

structure Bound (S : Dom D →L[ℂ] Dom D) (A : ℝ) : Prop where
  norm : ‖S‖ ≤ A
  right : ∀ {T : Dom D →L[ℂ] Dom D} {m : ℝ}, Small T m → Small (T*S) (A*m)
  shift : ∀ {T : Dom D →L[ℂ] Dom D} {m : ℝ} {Γ : Window E} {v : Finset E},
    Small T m → Covers Γ v → ‖defect (expectation D Γ) S T‖ ≤ A*(budget D v*m)

theorem nonneg (p : Bound S A) : 0 ≤ A := (norm_nonneg _).trans p.norm

theorem unit (D : Window E) : Bound (1 : Dom D →L[ℂ] Dom D) 1 := by
  constructor
  · exact opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul]; exact le_rfl)
  · intro T m h
    rwa [mul_one,one_mul]
  intro T m Γ v h _
  rw [defect,one_mul,mul_one,sub_self,norm_zero,one_mul]
  exact mul_nonneg (PacketBound.positive D v) (PacketBound.nonneg h)

theorem sub (p : Bound S A) (q : Bound U B) : Bound (S-U) (A+B) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add p.norm q.norm),?_,?_⟩
  · intro T m h r
    rw [mul_sub,sub_apply,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (p.right h r) (q.right h r))
  intro T m Γ v h w
  have k : defect (expectation D Γ) (S-U) T =
      defect (expectation D Γ) S T - defect (expectation D Γ) U T := by
    change test D Γ ((S-U)*T) - test D Γ (T*(S-U)) =
      (test D Γ (S*T)-test D Γ (T*S)) - (test D Γ (U*T)-test D Γ (T*U))
    rw [sub_mul,mul_sub,map_sub,map_sub]
    abel
  rw [k,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (p.shift h w) (q.shift h w))

theorem product (p : Bound S A) (q : Bound U B) : Bound (S*U) (A*B+A*B) := by
  have j := nonneg p
  have k := nonneg q
  have e : A*B ≤ A*B+A*B := le_add_of_nonneg_right (mul_nonneg j k)
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul p.norm q.norm (norm_nonneg _) j).trans e),?_,?_⟩
  · intro T m h r
    rw [← mul_assoc]
    refine (q.right (p.right h) r).trans ?_
    rw [← mul_assoc,mul_comm B A]
    exact mul_le_mul_of_nonneg_right e (PacketBound.nonneg h)
  intro T m Γ v h w
  rw [PacketBound.product]
  refine (norm_add_le _ _).trans ((add_le_add (p.shift (PacketBound.left h q.norm) w)
    (q.shift (p.right h) w)).trans ?_)
  exact le_of_eq (by ring)

end Continuum.PacketProducts
