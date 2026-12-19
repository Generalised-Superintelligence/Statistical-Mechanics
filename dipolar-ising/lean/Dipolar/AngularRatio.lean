module

public import Dipolar.AngularTable

/-!
# The product comparison relative to a quarter turn

Fix z = X(x)+X(y) = X(u). A pair of Jacobi factors divided by
its quarter-turn value has the form
    constant + slope · (5/4 − z) + ratio² · X(x)X(y).
The first two coefficients increase with the ratio on [0,1].
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
namespace Dipolar.AngularRatio

def ratio (r : ℝ) := 2*r/(1+r^2)
def base (u : ℝ) := 1+(3*u-u^2)/4
def slope (u : ℝ) := u+u^2
def edge (u t : ℝ) := base u + slope u * t
def norm (r : ℝ) := multiplier r (π/2)^2

variable {x y z u v r h t : ℝ}

theorem bounds (p : 0 ≤ r) : 0 ≤ ratio r ∧ ratio r ≤ 1 := by
  unfold ratio
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [sq_nonneg (1-r)])⟩

theorem monotone (p : 0 ≤ r) (l : r ≤ h) (a : h ≤ 1) : ratio r ≤ ratio h := by
  have b : 0 ≤ 1-r*h := sub_nonneg.mpr ((mul_le_of_le_one_right p a).trans (l.trans a))
  rw [ratio,ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr l) b]

theorem edge_mono (p : 0 ≤ u) (a : u ≤ v) (b : v ≤ 1) (k : 0 ≤ t) :
    edge u t ≤ edge v t := by
  have j := mul_nonneg (sub_nonneg.mpr a) (by linarith : 0 ≤ 3-u-v)
  have i := mul_nonneg (sub_nonneg.mpr a) (by linarith : 0 ≤ 1+u+v)
  unfold edge base slope
  linarith only [j,mul_nonneg i k]

theorem unit (p : 0 ≤ u) (b : u ≤ 1) (k : 0 ≤ t) : 1 ≤ edge u t := by
  simpa [edge,base,slope] using edge_mono le_rfl p b k

theorem normal (r : ℝ) : norm r = (1+r^2)^2 := by
  simp [norm,multiplier]

theorem product (r x y : ℝ) :
    multiplier r x * multiplier r y =
      norm r * (edge (ratio r) (5/4-(X x+X y)) + ratio r ^ 2 * (X x*X y)) := by
  rw [normal]
  unfold edge ratio slope base X multiplier
  field_simp
  ring

theorem boundary (r z : ℝ) :
    multiplier r z * multiplier r 0 = norm r * edge (ratio r) (5/4-X z) := by
  rw [product r z 0,show X 0 = 0 by simp [X]]
  ring

theorem compare (a : 0 ≤ u) (b : u ≤ ratio r) (c : 0 ≤ r)
    (d : t = 5/4-X z) (l : 0 ≤ t) (m : X z = X x+X y) :
    norm r * edge u t ≤ multiplier r z * multiplier r 0 ∧
    norm r * (u^2 * (X x*X y)) ≤
      multiplier r x * multiplier r y - multiplier r z * multiplier r 0 := by
  have e : 0 ≤ norm r := sq_nonneg _
  have k := edge_mono a b (bounds c).2 l
  rw [boundary,product,← m,← d]
  refine ⟨mul_le_mul_of_nonneg_left k e,?_⟩
  rw [mul_add,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a b 2)
    (mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1)) e

end Dipolar.AngularRatio
