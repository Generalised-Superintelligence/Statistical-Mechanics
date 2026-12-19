module

public import Continuum.OrthogonalJoin
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Two copies of a Hilbert space and their diagonal operators
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.SpectrumCount (Light)
open Continuum.OrthogonalJoin (embed)
open WithLp
namespace Continuum.Copies

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Pair (H : Type*) := WithLp 2 (H × H)

def left : H →L[ℂ] Pair H :=
  (prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L inl ℂ H H

def right : H →L[ℂ] Pair H :=
  (prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L inr ℂ H H

def block (A B : H →L[ℂ] H) := embed left A + embed right B

omit [CompleteSpace H] in
theorem first (x y : H) : ⟪left x,left y⟫_ℂ = ⟪x,y⟫_ℂ := by
  change ⟪x,y⟫_ℂ + ⟪(0:H),0⟫_ℂ = _
  simp

omit [CompleteSpace H] in
theorem second (x y : H) : ⟪right x,right y⟫_ℂ = ⟪x,y⟫_ℂ := by
  change ⟪(0:H),0⟫_ℂ + ⟪x,y⟫_ℂ = _
  simp

omit [CompleteSpace H] in
theorem separate (x y : H) : ⟪left x,right y⟫_ℂ = 0 := by
  change ⟪x,0⟫_ℂ + ⟪0,y⟫_ℂ = _
  simp

theorem fst (x : Pair H) : adjoint left x = x.fst := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,prod_inner_apply]
  change ⟪y,x.fst⟫_ℂ + ⟪(0:H),x.snd⟫_ℂ = _
  simp

theorem snd (x : Pair H) : adjoint right x = x.snd := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,prod_inner_apply]
  change ⟪(0:H),x.fst⟫_ℂ + ⟪y,x.snd⟫_ℂ = _
  simp

theorem action (A B : H →L[ℂ] H) (x : Pair H) :
    block A B x = toLp 2 (A x.fst,B x.snd) := by
  rw [block,add_apply,embed,embed,comp_apply,comp_apply,comp_apply,comp_apply,fst,snd]
  change toLp 2 (A x.fst,(0:H)) + toLp 2 ((0:H),B x.snd) = _
  simp [← WithLp.toLp_add]

theorem adj (A B : H →L[ℂ] H) : adjoint (block A B) = block (adjoint A) (adjoint B) := by
  simp only [block,embed,map_add,adjoint_comp,adjoint_adjoint,comp_assoc]

theorem norm (A B : H →L[ℂ] H) (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) : ‖block A B‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [action,one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  · exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) a)
  exact (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) b)

theorem spectrum {A B : H →L[ℂ] H} (s : Spectrum A) (t : Spectrum B)
    (p : RankShift.Admissible s) (q : RankShift.Admissible t) :
    ∃ w : Spectrum (block A B), RankShift.Admissible w ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → Summable (fun i => f (s.level i)) →
        Summable (fun i => f (t.level i)) →
        (∑' i, f (w.level i)) = (∑' i, f (s.level i)) + ∑' i, f (t.level i) :=
  OrthogonalJoin.add s t left right p q first second separate

end Continuum.Copies
