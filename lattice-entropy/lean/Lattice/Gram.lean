module

public import Lattice.Symbol
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.LinearCombination

/-!
# Every finite compression is a positive contraction

A factor of the occupation is placed on each of the two Fourier
vectors. The same construction with the vacant fraction produces
the complementary matrix.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Set UnitAddTorus
open scoped ComplexConjugate ComplexOrder MatrixOrder
open Lattice.Crystal Lattice.Symbol
namespace Lattice.Gram

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def wave (a : UnitAddTorus d → ℝ) (h : d → ℤ) (t : UnitAddTorus d) :=
  (Real.sqrt (a t):ℂ) * mFourier (-h) t

theorem bounded (n : d → ℤ) (t : UnitAddTorus d) : ‖mFourier n t‖ ≤ 1 :=
  (mFourier n).norm_coe_le_norm t |>.trans_eq mFourier_norm

theorem square_integrable (ha : Occupation a) (h : d → ℤ) :
    MemLp (wave a h) 2 (volume : Measure (UnitAddTorus d)) := by
  refine MemLp.of_bound
    (ha.meas.sqrt.complex_ofReal.mul (mFourier (-h)).continuous.measurable).aestronglyMeasurable
    1 ?_
  refine ae_of_all _ fun t => ?_
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (bounded _ _)).trans
    (Real.sqrt_le_one.mpr (ha.bounds t).2)

def vector (ha : Occupation a) (h : d → ℤ) := (square_integrable ha h).toLp _

theorem inner_eq (ha : Occupation a) (i j : d → ℤ) :
    inner ℂ (vector ha i) (vector ha j) = coeff a (j-i) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(square_integrable ha i).coeFn_toLp,(square_integrable ha j).coeFn_toLp]
    with t hi hj
  unfold vector
  rw [hi,hj,RCLike.inner_apply,smul_eq_mul,wave,wave,map_mul,Complex.conj_ofReal,
      ← mFourier_neg,neg_neg,neg_sub,sub_eq_add_neg,mFourier_add]
  have e : (Real.sqrt (a t):ℂ) ^ 2 = a t := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (ha.bounds t).1]
  linear_combination mFourier i t * mFourier (-j) t * e

theorem gram_eq (ha : Occupation a) (A : Finset (d → ℤ)) :
    compression (coeff a) A = Matrix.gram ℂ (fun i : A => vector ha i.1) :=
  Matrix.ext fun i j => (inner_eq ha i.1 j.1).symm

theorem positive (ha : Occupation a) (A : Finset (d → ℤ)) :
    (compression (coeff a) A).PosSemidef := by
  rw [gram_eq ha]
  exact Matrix.posSemidef_gram _ _

omit [Fintype d] in
theorem vacant (ha : Occupation a) : Occupation (fun t => 1 - a t) := by
  refine ⟨measurable_const.sub ha.meas,fun t => ?_⟩
  exact ⟨sub_nonneg.mpr (ha.bounds t).2,sub_le_self _ (ha.bounds t).1⟩

theorem integrable_entry (ha : Occupation a) (h : d → ℤ) :
    Integrable (fun t => mFourier (-h) t * (a t:ℂ)) := by
  exact ha.integral.ofReal.bdd_mul (mFourier (-h)).continuous.aestronglyMeasurable
    (ae_of_all _ (bounded _))

theorem complement (ha : Occupation a) (h : d → ℤ) :
    coeff (fun t => 1-a t) h = (∫ t, mFourier (-h) t) - coeff a h := by
  simp only [coeff,mFourierCoeff,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]
  exact integral_sub ((mFourier (-h)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_entry ha h)

theorem unit [DecidableEq d] (i j : d → ℤ) :
    (∫ t, mFourier (-(j-i)) t) = if i = j then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) (-i) (-j)
  simp only [mFourierLp,ContinuousMap.inner_toLp,← mFourier_neg,← mFourier_add,neg_neg,
    neg_inj] at h
  rw [neg_sub,sub_eq_add_neg,add_comm]
  exact h

theorem complement_matrix [DecidableEq d] (ha : Occupation a) (A : Finset (d → ℤ)) :
    compression (coeff (fun t => 1-a t)) A = 1 - compression (coeff a) A := by
  classical
  ext i j
  rw [Matrix.sub_apply,Matrix.one_apply]
  simp only [compression,complement ha,unit,Subtype.val_inj]

theorem contraction [DecidableEq d] (ha : Occupation a) (A : Finset (d → ℤ)) :
    0 ≤ compression (coeff a) A ∧ compression (coeff a) A ≤ 1 := by
  refine ⟨(positive ha A).nonneg,Matrix.le_iff.mpr ?_⟩
  rw [← complement_matrix ha]
  exact positive (vacant ha) A

end Lattice.Gram
