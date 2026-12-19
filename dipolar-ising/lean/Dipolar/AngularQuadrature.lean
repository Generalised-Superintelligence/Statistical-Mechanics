module

public import Dipolar.AngularArea
public import Dipolar.AngularCells

/-!
# An integrated mixed derivative estimate at fixed Fourier radius
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
open Dipolar.AngularRounding Dipolar.AngularEvaluation Dipolar.AngularMeasure
open Dipolar.FourierSquare (difference dipole)
open Set MeasureTheory
open Dipolar.AngularArea
namespace Dipolar.AngularQuadrature

def poly (t : ℝ) := (391 + 221*t + 134*t^2 + 82*t^3 + 46*t^4)/1000

variable {x y z t s : ℝ}

theorem region (a : X z = X x + X y) (b : t = 5/4-X z) (h : 0 ≤ t) (n : ℕ)
    (k : 1+n < N) :
    weight (block 1 n) t (X x * X y) ≤
      ∫ s in Ioc (cutoff (1+n)) (cutoff 1), difference x y z 0 s := by
  induction n with
  | zero => simp [block,weight,value,AngularTable.zero]
  | succ n ih =>
    have g : 0 < 1+n := by omega
    have u : 1+n < N := by omega
    have d : Disjoint (Ioc (cutoff (1+n+1)) (cutoff (1+n)))
        (Ioc (cutoff (1+n)) (cutoff 1)) :=
      Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    have e := FourierSquare.integrable x y z 0
    have r := setIntegral_union d measurableSet_Ioc
      (e.mono_set (AngularArea.subset (by omega) k)) (e.mono_set (AngularArea.subset g u))
    rw [Ioc_union_Ioc_eq_Ioc (AngularMeasure.reverse g (by omega))
      (AngularMeasure.reverse (by decide) (by omega))] at r
    rw [block,← Nat.add_assoc 1 n 1,r]
    have c := cell g k a b h
    specialize ih u
    unfold weight at *
    rw [plus,mul_add,add_div,add_mul]
    linarith only [c,ih]

theorem nonnegative (a : X z = X x + X y) (h : 0 < s) :
    0 ≤ difference x y z 0 s := by
  have k := exp_lt_one_iff.mpr (neg_neg_of_pos h)
  obtain ⟨r,e⟩ := SecondSquare.edge a
  have w := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  have g : 0 ≤ AngularProduct.gap x y z 0 := by rw [e];positivity
  have u := AngularProduct.product (exp_pos _) k r g
  rw [FourierSquare.factorization h]
  exact mul_nonneg (PlaneKernel.density_nn h)
    (nonneg_of_mul_nonneg_right (le_trans (by positivity) u) (pow_pos (sub_pos.mpr k) _))

theorem integral (a : X z = X x + X y) (b : t = 5/4-X z) (h : 0 ≤ t) :
    weight (block 1 719) t (X x * X y) ≤ 2 * (dipole x y - dipole z 0) := by
  have k : 1+719 < N := by decide
  have u : Ioc (cutoff (1+719)) (cutoff 1) ⊆ Ioi (0:ℝ) := AngularArea.subset (by decide) k
  have e : 0 ≤ᵐ[volume.restrict (Ioi 0)] difference x y z 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact nonnegative a hs
  have j := setIntegral_le_integral (s := Ioc (cutoff (1+719)) (cutoff 1))
    (FourierSquare.integrable x y z 0) e
  rw [Measure.restrict_restrict_of_subset u,FourierSquare.integrated] at j
  exact (region a b h _ k).trans j

theorem rounded (h : 0 ≤ t) : poly t ≤ value (block 1 719) t/T := by
  rw [AngularCells.sum]
  norm_num [value,poly,T]
  linarith only [h,sq_nonneg t,pow_nonneg h 3,pow_nonneg h 4]

theorem edge (a : X z = X x + X y) (l : X x + X y ≤ 5/4) :
    dipole z 0 + poly (5/4-(X x+X y)) * (X x * X y) ≤ dipole x y := by
  have h := sub_nonneg.mpr l
  have k := integral a (by rw [a] : 5/4-(X x+X y) = 5/4-X z) h
  have w := mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1
  unfold weight at k
  rw [mul_div_assoc] at k
  linarith only [k,mul_le_mul_of_nonneg_right (rounded h) w]

end Dipolar.AngularQuadrature
