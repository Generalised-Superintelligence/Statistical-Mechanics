module

public import Continuum.WeightExpansion

/-!
# Basis-independent diagonal sums and cyclic trace identities
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
namespace Continuum.TraceForm

universe u
variable {H G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {A B : H →L[ℂ] H} {F : (H →L[ℂ] H) →L[ℂ] ℂ}
variable {s t : ℂ}

def Has (A : H →L[ℂ] H) (s : ℂ) : Prop :=
  ∀ {I : Type u} (b : HilbertBasis I ℂ H), HasSum (fun i => ⟪b i,A (b i)⟫_ℂ) s

theorem unique (a : Has A s) (b : Has A t) : s = t := by
  obtain ⟨I,c,_⟩ := exists_hilbertBasis ℂ H
  exact (a c).unique (b c)

omit [CompleteSpace H] in
theorem zero : Has (0 : H →L[ℂ] H) 0 := by
  intro I b
  exact hasSum_zero.congr_fun fun i => by simp

omit [CompleteSpace H] in
theorem smul (a : Has A s) (c : ℂ) : Has (c • A) (c * s) := by
  intro I b
  exact ((a b).mul_left c).congr_fun fun i => by rw [smul_apply,inner_smul_right]

omit [CompleteSpace H] in
theorem add (a : Has A s) (b : Has B t) : Has (A+B) (s+t) := by
  intro I c
  exact ((a c).add (b c)).congr_fun fun i => by rw [add_apply,inner_add_right]

omit [CompleteSpace H] in
theorem sub (a : Has A s) (b : Has B t) : Has (A-B) (s-t) := by
  intro I c
  exact ((a c).sub (b c)).congr_fun fun i => by rw [sub_apply,inner_sub_right]

theorem star (a : Has A s) : Has (adjoint A) (conj s) := by
  intro I b
  refine ((a b).mapL Complex.conjCLE.toContinuousLinearMap).congr_fun fun i => ?_
  rw [adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

omit [CompleteSpace H] in
theorem weighted (a : Represents A F) (L R : H →L[ℂ] H) :
    Has (L*A*R) (F (R*L)) := fun b => a b L R

omit [CompleteSpace H] in
theorem right (a : Represents A F) (R : H →L[ℂ] H) : Has (A*R) (F R) := by
  intro I b
  simpa only [one_mul,mul_one] using weighted a 1 R b

omit [CompleteSpace H] in
theorem left (a : Represents A F) (L : H →L[ℂ] H) : Has (L*A) (F L) := by
  intro I b
  simpa only [one_mul,mul_one] using weighted a L 1 b

omit [CompleteSpace H] in
theorem factor (a : Represents A F) (L R : H →L[ℂ] H) :
    Represents (L*A*R) (F.comp (mulLeftRight ℂ (H →L[ℂ] H) R L)) := by
  intro I b M N
  rw [comp_apply,mulLeftRight_apply,← mul_assoc R, mul_assoc _ M]
  exact a b (M*L) (R*N)

end Continuum.TraceForm
