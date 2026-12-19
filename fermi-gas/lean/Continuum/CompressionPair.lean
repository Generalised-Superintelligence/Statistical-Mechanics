module

public import Continuum.BalancedPair
public import Continuum.SpectralHessian

/-!
# Transferring the two-point response to spatial operators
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
open Continuum.DressedProjection (Solves Separates left right)
namespace Continuum.CompressionPair

universe u
variable {H G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {T : G →L[ℂ] H} {X Y V : H →L[ℂ] H} {R : G →L[ℂ] G}

def push (T : G →L[ℂ] H) (R : G →L[ℂ] G) := T ∘L R ∘L adjoint T
def pull (T : G →L[ℂ] H) (X : H →L[ℂ] H) := adjoint T ∘L X ∘L T

theorem push_one (T : G →L[ℂ] H) : push T 1 = T ∘L adjoint T := rfl

theorem solved (h : IsUnit (1+pull T V)) :
    Solves (push T 1) (push T (ResolventPath.res (pull T V))) V := by
  let R := ResolventPath.res (pull T V)
  have l : R + R * pull T V = 1 := by
    simpa only [R,ResolventPath.res,mul_one,mul_add] using Ring.inverse_mul_cancel (1+pull T V) h
  have r : R + pull T V * R = 1 := by
    simpa only [R,ResolventPath.res,one_mul,add_mul] using Ring.mul_inverse_cancel (1+pull T V) h
  constructor
  · rw [left,sub_mul,one_mul,sub_eq_iff_eq_add]
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg T (DFunLike.congr_fun l.symm (adjoint T x)) |>.trans (map_add T _ _)
  · rw [right,mul_sub,mul_one,sub_eq_iff_eq_add]
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg T (DFunLike.congr_fun r.symm (adjoint T x)) |>.trans (map_add T _ _)

theorem response (p : SquareSum.Finite T) (x : X*X = X) (y : Y*Y = Y)
    {F : (G →L[ℂ] G) →L[ℂ] ℂ} (a : Represents (pull T X) F) (R : G →L[ℂ] G) :
    Has (Cross X (push T R) Y * Cross Y (push T R) X)
      (F (R * pull T Y * R)) := by
  let L := X ∘L T ∘L R
  let N := (pull T Y * R) ∘L adjoint T ∘L X
  have l : SquareSum.Finite L := SquareSum.left X (SquareSum.right R p)
  have n : SquareSum.Finite N := SquareSum.left (pull T Y * R)
    (SquareSum.right X (SquareSum.star p))
  have e : Has ((pull T Y*R)*pull T X*R) (F (R*pull T Y*R)) := by
    rw [mul_assoc R]
    exact TraceForm.weighted a _ _
  have u : (N ∘L L) = (pull T Y*R)*pull T (X*X)*R := rfl
  rw [x] at u
  have d : Has (N ∘L L) (F (R*pull T Y*R)) := by rw [u]; exact @e
  have w : Cross X (push T R) Y * Cross Y (push T R) X = L ∘L N := by
    rw [Cross,Cross,mul_assoc X _ Y,mul_assoc,mul_assoc,mul_assoc,← mul_assoc Y Y,y]
    rfl
  rw [w]
  intro I b
  exact TraceCycle.cycle l n d b

end Continuum.CompressionPair
