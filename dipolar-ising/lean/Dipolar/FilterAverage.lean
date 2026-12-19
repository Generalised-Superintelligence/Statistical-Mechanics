module

public import Dipolar.HeatPolynomial

/-!
# A two-component lower bound at fixed heat time

The reserved coefficient multiplies the excess square penalty over
twice the magnetization. The other coefficient is the full value of
the product at the quarter turn in both directions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Real Topology
open Dipolar.Torus Dipolar.Stationary Dipolar.SpectralLaw Dipolar.IntegerFilter
open Dipolar.PositiveFilters Dipolar.HeatPolynomial Dipolar.Corners
open Dipolar.GaussianTheta Dipolar.GaussianProduct

namespace Dipolar.FilterAverage

def bias (μ : Measure Config) := 2 * |magnetization μ|
def slack (μ : Measure Config) := SpectralGap.cost (pair μ) - bias μ
def approx (q : ℝ) (n : ℕ) (t : Space) :=
  reduced q n (X east t) * reduced q n (X north t)
def mid (q : ℝ) (n : ℕ) := stage q (n+1) (π/2) - stage q (n+1) π

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}
  {f g : ℝ → ℝ} {q d : ℝ}

theorem bias_nn (μ : Measure Config) : 0 ≤ bias μ :=
  mul_nonneg (by norm_num) (abs_nonneg _)

theorem slack_nn (inv : Invariant μ) : 0 ≤ slack μ := sub_nonneg.mpr (Corners.field inv)

theorem product (inv : Invariant μ) (p : Represents (pair μ) ν) (pf : Positive f)
    (pg : Positive g) :
    f 1 * g 1 * bias μ ≤ ∫ t, SpectralGap.square t *
      (f (X east t) * g (X north t)) ∂(ν : Measure Space) := by
  simpa only [weight,mul_one,SpectralGap.square,east,north,bias] using
    PositiveFilters.polynomial inv p pf pg east north [east,north] (by decide)

@[fun_prop] theorem continuous_square : Continuous SpectralGap.square := by
  unfold SpectralGap.square; fun_prop

theorem combined (inv : Invariant μ) (p : Represents (pair μ) ν)
    (hd : 0 ≤ d) (pf : Positive f) :
    d^2 * slack μ + (d + f 1)^2 * bias μ ≤
      ∫ t, X east t * (d+f (X east t)) * (X north t * (d+f (X north t)))
        ∂(ν : Measure Space) := by
  let A := fun t => f (X east t)
  let B := fun t => f (X north t)
  have ca : Continuous A := pf.continuous.comp (continuous_X east)
  have cb : Continuous B := pf.continuous.comp (continuous_X north)
  have e (t : Space) : X east t * (d+f (X east t)) * (X north t * (d+f (X north t))) =
      d^2 * SpectralGap.square t + SpectralGap.square t * (A t * (d+B t)) +
        SpectralGap.square t * (d*B t) := by
    simp only [A,B,X,east,north,SpectralGap.square]
    ring
  simp_rw [e]
  have i : Continuous (fun t => d^2 * SpectralGap.square t) :=
    continuous_const.mul continuous_square
  have j : Continuous (fun t => SpectralGap.square t * (A t * (d+B t))) :=
    continuous_square.mul (ca.mul (continuous_const.add cb))
  have k : Continuous (fun t => SpectralGap.square t * (d*B t)) :=
    continuous_square.mul (continuous_const.mul cb)
  have ij : Continuous (fun t => d^2 * SpectralGap.square t +
      SpectralGap.square t * (A t * (d+B t))) := i.add j
  rw [integrated ν ij k,integrated ν i j,integral_const_mul,SpectralGap.square_eq p]
  have h := product inv p pf (.add (.const hd) pf)
  have r := product inv p (.const hd) pf
  unfold A B slack
  linarith only [h,r]

theorem finite (inv : Invariant μ) (p : Represents (pair μ) ν)
    (hq : 0 < q) (lt : q < 1) (hd : 0 ≤ d) (n : ℕ)
    (ub : d ≤ base q n / coeff q (n+1) 0) :
    d^2 * slack μ + mid q n ^ 2 * bias μ ≤ ∫ t, approx q n t ∂(ν : Measure Space) := by
  obtain ⟨f,pf,h⟩ := HeatPolynomial.remove hq lt n ub
  have e (t : Space) : approx q n t =
      X east t * (d+f (X east t)) * (X north t * (d+f (X north t))) := by
    obtain ⟨x,y,u⟩ := angles t
    simp only [approx,X,east,north,u,Int.cast_one,Int.cast_zero,zero_mul,one_mul,
      add_zero,zero_add,reduced_eq hq lt,h]
  have r : mid q n = d + f 1 := by simpa only [mid,cos_pi_div_two,add_zero,one_mul] using h (π/2)
  simp_rw [e,r]
  exact combined inv p hd pf

theorem approx_continuous (hq : 0 < q) (n : ℕ) : Continuous (approx q n) := by
  have c : Continuous (reduced q n) :=
    ((polynomial_positive hq _).continuous.sub continuous_const).div_const _
  exact (c.comp (continuous_X _)).mul (c.comp (continuous_X _))

theorem approx_bound (hq : 0 < q) (lt : q < 1) (n : ℕ) (t : Space) :
    ‖approx q n t‖ ≤ (2 * ∑' k, gaussian q k)^2 := by
  have b (x : ℝ) : ‖reduced q n (1+cos x)‖ ≤ 2 * ∑' k, gaussian q k := by
    rw [reduced_eq hq lt,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (stage_bound hq lt _ _) (stage_bound hq lt _ _))
  obtain ⟨x,y,u⟩ := angles t
  simp only [approx,X,east,north,u,Int.cast_one,Int.cast_zero,zero_mul,one_mul,add_zero,
    zero_add,norm_mul,pow_two]
  exact mul_le_mul (b x) (b y) (norm_nonneg _) ((norm_nonneg _).trans (b x))

end Dipolar.FilterAverage
