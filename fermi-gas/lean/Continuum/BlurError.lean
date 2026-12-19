module

public import Continuum.HeatTransfer

/-!
# Cancellation at low frequency and at short distance

Write the reciprocal size as t³ and take a Gaussian increment of
size t². For the difference of two deficits with the same first
variation, the short-distance estimate is quadratic. Splitting the
error itself with the Gaussian multiplier lets us use the Lipschitz
estimate for the remaining part. No spectral density is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.HeatTransfer
namespace Continuum.BlurError

variable {E : Type*} [NormedAddCommGroup E]

structure Regular (F : E → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  shift : ∀ x y, |F (x+y)-F x| ≤ C*‖y‖
  quadratic : ∀ y, |F y| ≤ C*‖y‖^2

def error (F : E → ℝ) (x y : E) := F x - (F (x+y)-F y)

variable {F : E → ℝ} {C t : ℝ} (p : Regular F C)
include p

theorem linear (x y : E) : |error F x y| ≤ 2*C*‖y‖ := by
  have d : F 0 = 0 := by
    have h := p.quadratic 0
    simpa using h
  have u := p.shift 0 y
  rw [zero_add,d,sub_zero] at u
  rw [error,show F x - (F (x+y)-F y) = F y-(F (x+y)-F x) by ring]
  exact (abs_sub ..).trans ((add_le_add u (p.shift x y)).trans (le_of_eq (by ring)))

theorem quadratic (x y : E) : |error F x y| ≤ 3*C*(‖x‖^2+‖y‖^2) := by
  refine (abs_sub ..).trans ((add_le_add (p.quadratic _) ((abs_sub ..).trans
    (add_le_add (p.quadratic _) (p.quadratic _)))).trans ?_)
  have e : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
    nlinarith only [sq_nonneg (‖x‖-‖y‖)]
  linarith only [mul_le_mul_of_nonneg_left e p.nonneg]

variable [NormedSpace ℝ E]

theorem low (d : 0 ≤ t) (x : E) :
    |heat (t^2) x * F (t^3 • x)| ≤ 2*C*t^2*(1-heat (t^2) x) := by
  rw [abs_mul,abs_of_pos (positive _ _)]
  refine (mul_le_mul_of_nonneg_left (p.quadratic _) (positive _ _).le).trans ?_
  rw [norm_smul_of_nonneg (pow_nonneg d 3)]
  linarith only [mul_le_mul_of_nonneg_left (paid (t^2) x) (mul_nonneg p.nonneg (sq_nonneg t))]

theorem split (d : 0 ≤ t) (x z : E) :
    |error F (t^3 • x) (t^2 • z)| ≤
      (6*C + 2*C*‖z‖)*t^2*(1-heat (t^2) x) + 3*C*t^4*‖z‖^2 := by
  have m := mul_le_mul_of_nonneg_left (linear p (t^3 • x) (t^2 • z))
    (sub_nonneg.mpr (le_one (t^2) x))
  have n := mul_le_mul_of_nonneg_left (quadratic p (t^3 • x) (t^2 • z))
    (positive (t^2) x).le
  rw [norm_smul_of_nonneg (sq_nonneg t)] at m
  rw [norm_smul_of_nonneg (pow_nonneg d 3),norm_smul_of_nonneg (sq_nonneg t)] at n
  have u := mul_le_mul_of_nonneg_left (paid (t^2) x) (mul_nonneg p.nonneg (sq_nonneg t))
  have v := mul_le_mul_of_nonneg_right (le_one (t^2) x)
    (mul_nonneg (mul_nonneg p.nonneg (pow_nonneg d 4)) (sq_nonneg ‖z‖))
  linarith only [m,n,u,v]

end Continuum.BlurError
