module

public import Continuum.LogPotential

/-!
# The mixed finite difference of the log determinant
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res affine line regular cont)
open Continuum.LogPotential (potential gradient)
namespace Continuum.MixedHessian

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {F G : (H →L[ℂ] H) →L[ℂ] ℂ}

variable {C : H →L[ℂ] H} {J : (H →L[ℂ] H) →L[ℂ] ℂ}

/-- The second variation in two distinct directions. The background C is fixed. -/
def response (F : (H →L[ℂ] H) →L[ℂ] ℂ) (A B C : H →L[ℂ] H) (u v : ℝ) :=
  let R := res (u • A + (v • B+C))
  F (R * B * R)

theorem change (F : (H →L[ℂ] H) →L[ℂ] ℂ) {u : ℝ}
    (h : ∀ v ∈ unit, IsUnit (1+(u • A+(v • B+C)))) :
    F (res (u • A+(B+C))) - F (res (u • A+C)) =
      ∫ v in (0:ℝ)..1, -response F A B C u v := by
  let p := fun v : ℝ => u • A+(v • B+C)
  have d : ContinuousOn (fun v => res (p v)) unit := regular
    (show Continuous p by unfold p; fun_prop).continuousOn h
  have g := SquareFTC.ftc (f := fun v => F (res (p v)))
    (g := fun v => -response F A B C u v)
    (fun v hv => line F ((affine B C v).const_add (u • A)) (h v hv))
    (F.continuous.comp_continuousOn ((d.mul continuousOn_const).mul d)).neg
  simp only [p,one_smul,zero_smul,zero_add] at g
  exact g.symm

theorem difference (a : Represents A F) (b : Represents B G) (c : Represents C J)
    (h : ∀ t ∈ unit, ∀ u ∈ unit, ∀ v ∈ unit, IsUnit (1+t • (u • A+(v • B+C)))) :
    potential (A+(B+C)) (F+(G+J)) - potential (B+C) (G+J) -
      (potential (A+C) (F+J) - potential C J) =
        -(∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, response F A B C u v) := by
  have q := fun t ht u hu => h t ht u hu 1 (right_mem_Icc.mpr zero_le_one)
  have r := fun t ht u hu => h t ht u hu 0 (left_mem_Icc.mpr zero_le_one)
  simp only [one_smul,zero_smul,zero_add] at q r
  rw [gradient a (TraceWeight.add b c) q,gradient a c r]
  have s := h 1 (right_mem_Icc.mpr zero_le_one)
  have p := q 1 (right_mem_Icc.mpr zero_le_one)
  have o := r 1 (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul] at p o s
  rw [← intervalIntegral.integral_sub
    (SquareFTC.integrate (cont F (p := fun u : ℝ => u • A+(B+C)) (by fun_prop) p))
    (SquareFTC.integrate (cont F (p := fun u : ℝ => u • A+C) (by fun_prop) o)),← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro u hu
  dsimp only
  rw [change F (s u hu),intervalIntegral.integral_neg]

end Continuum.MixedHessian
