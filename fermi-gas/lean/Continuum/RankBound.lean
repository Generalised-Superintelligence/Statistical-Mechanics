module

public import Continuum.RankExpansion

/-!
# Sums of rank-one operators with a prescribed power bound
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
namespace Continuum.RankBound

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {q M N : ℝ}

/-- A factorization with nonnegative weights. Its cost bounds the
integrated spectral shift, without using a Schatten ideal library. -/
def Cost (A : H →L[ℂ] H) (q M : ℝ) : Prop :=
  ∃ (ι : Type u) (w : ι → ℝ) (x y : ι → H), Resolves A w x y ∧
    Summable (fun i => w i^q) ∧ (∑' i, w i^q) ≤ M

section
omit [CompleteSpace H] [CompleteSpace G]

theorem mono (h : Cost A q M) (t : M ≤ N) : Cost A q N := by
  obtain ⟨ι,w,x,y,p,v,l⟩ := h
  exact ⟨ι,w,x,y,p,v,l.trans t⟩

theorem nonneg (h : Cost A q M) : 0 ≤ M := by
  obtain ⟨ι,w,x,y,p,_,l⟩ := h
  exact le_trans (tsum_nonneg fun i => Real.rpow_nonneg (p.pos i) q) l

theorem add (h : Cost A q M) (j : Cost B q N) : Cost (A+B) q (M+N) := by
  obtain ⟨ι,w,x,y,p,v,l⟩ := h
  obtain ⟨κ,z,a,b,t,u,m⟩ := j
  refine ⟨ι ⊕ κ,Sum.elim w z,Sum.elim x a,Sum.elim y b,⟨?_,?_,?_,
    Summable.sum _ p.finite t.finite,HasSum.sum p.expansion t.expansion⟩,Summable.sum _ v u,?_⟩
  · exact Sum.rec p.pos t.pos
  · exact Sum.rec p.left t.left
  · exact Sum.rec p.right t.right
  rw [Summable.tsum_sum v u]
  exact add_le_add l m

theorem scale (h : Cost A q M) (c : ℂ) : Cost (c • A) q (‖c‖^q*M) := by
  obtain ⟨ι,w,x,y,p,v,l⟩ := h
  let d := (↑‖c‖:ℂ)⁻¹ * c
  have e : (↑‖c‖:ℂ) * d = c := by
    by_cases g : c = 0
    · simp [d,g]
    exact mul_inv_cancel_left₀ (by exact_mod_cast (norm_ne_zero_iff.mpr g)) c
  have r : ‖d‖ ≤ 1 := by
    unfold d
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_le_one
  refine ⟨ι,fun i => ‖c‖*w i,fun i => d • x i,y,⟨fun i => mul_nonneg (norm_nonneg _) (p.pos i),
    ?_,p.right,p.finite.mul_left _,?_⟩,?_,?_⟩
  · intro i
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) r).trans (p.left i)
  · refine (p.expansion.const_smul c).congr_fun fun i => ?_
    apply ContinuousLinearMap.ext
    intro f
    simp only [smul_apply,rankOne_apply,smul_smul,Complex.ofReal_mul]
    congr 1
    linear_combination (w i : ℂ) * ⟪y i,f⟫_ℂ * e
  · simpa only [Real.mul_rpow (norm_nonneg c) (p.pos _)] using v.mul_left (‖c‖^q)
  simp_rw [Real.mul_rpow (norm_nonneg c) (p.pos _)]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem sub (h : Cost A q M) (j : Cost B q N) : Cost (A-B) q (M+N) := by
  simpa only [norm_neg,norm_one,Real.one_rpow,one_mul,neg_one_smul,sub_eq_add_neg] using
    add h (scale j (-1))

end

theorem sandwich (h : Cost A q M) (S T : H →L[ℂ] G) (a : ‖S‖ ≤ 1) (b : ‖T‖ ≤ 1) :
    Cost (S ∘L A ∘L adjoint T) q M := by
  obtain ⟨ι,w,x,y,p,v,l⟩ := h
  refine ⟨ι,w,S ∘ x,T ∘ y,⟨p.pos,fun i => (S.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) a).trans (p.left i)),fun i => (T.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) b).trans (p.right i)),p.finite,?_⟩,v,l⟩
  have j := (p.expansion.mapL (precomp H (adjoint T))).mapL (postcomp G S)
  refine j.congr_fun fun i => ?_
  change _ = S ∘L ((w i:ℂ) • rankOne ℂ (x i) (y i)) ∘L adjoint T
  rw [smul_comp,rankOne_comp,adjoint_adjoint,comp_smul,comp_rankOne]
  rfl

theorem positive (s : Spectrum A) (h : Summable fun i => s.level i^q)
    (p : (∑' i, s.level i^q) ≤ M) : Cost A q M := by
  refine ⟨s.I,s.level,s.basis,s.basis,⟨s.positive,fun i => (s.basis.orthonormal.norm_eq_one i).le,
    fun i => (s.basis.orthonormal.norm_eq_one i).le,s.finite,?_⟩,h,p⟩
  have t := DiagonalTrace.converges s.basis s.finite
  rw [← s.operator] at t
  exact t

end Continuum.RankBound
