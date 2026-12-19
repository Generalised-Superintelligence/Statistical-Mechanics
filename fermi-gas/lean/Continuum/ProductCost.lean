module

public import Continuum.PhaseDefect
public import Continuum.RankSum

/-!
# A linear commutator bound for products of contractions
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.RankExpansion (Resolves)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
namespace Continuum.ProductCost

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {U V K : H →L[ℂ] H} {q M N : ℝ}

omit [CompleteSpace H] in
theorem zero : Cost (0 : H →L[ℂ] H) q 0 := by
  let ι := ULift.{u} Empty
  refine ⟨ι,fun _ => 0,fun _ => 0,fun _ => 0,⟨fun _ => le_rfl,fun _ => by simp,
    fun _ => by simp,summable_zero,?_⟩,(hasSum_fintype _).summable,?_⟩
  · simp
  simp

theorem left (h : Cost A q M) (p : ‖U‖ ≤ 1) : Cost (U ∘L A) q M := by
  have j := RankBound.sandwich h U (ContinuousLinearMap.id ℂ H) p
    (opNorm_le_bound _ zero_le_one (by simp))
  rw [adjoint_id,comp_id] at j
  exact j

theorem right (h : Cost A q M) (p : ‖U‖ ≤ 1) : Cost (A ∘L U) q M := by
  have j := RankBound.sandwich h (ContinuousLinearMap.id ℂ H) (adjoint U)
    (opNorm_le_bound _ zero_le_one (by simp)) (by rw [adjoint.norm_map]; exact p)
  rw [adjoint_adjoint,id_comp] at j
  exact j

omit [CompleteSpace H] in
theorem rule (U V K : H →L[ℂ] H) :
    comm (U ∘L V) K = U ∘L comm V K + comm U K ∘L V := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [PhaseDefect.comm,comp_apply,sub_apply,add_apply,map_sub]
  abel

theorem product (a : ‖U‖ ≤ 1) (b : ‖V‖ ≤ 1)
    (h : Cost (comm U K) q M) (j : Cost (comm V K) q N) :
    Cost (comm (U ∘L V) K) q (M+N) := by
  rw [rule,add_comm M]
  exact RankBound.add (left j a) (right h b)

omit [CompleteSpace H] in
theorem power (a : ‖U‖ ≤ 1) (n : ℕ) : ‖U^n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact opNorm_le_bound _ zero_le_one (by simp)
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ih).trans a)

theorem times (a : ‖U‖ ≤ 1) (h : Cost (comm U K) q M) (n : ℕ) :
    Cost (comm (U^n) K) q (n*M) := by
  induction n with
  | zero =>
    rw [pow_zero,PhaseDefect.comm,Nat.cast_zero,zero_mul]
    change Cost (K-K) q 0
    rw [sub_self]
    exact zero
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact product (power a n) a ih h

end Continuum.ProductCost
