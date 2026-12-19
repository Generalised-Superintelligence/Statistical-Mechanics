module

public import Dipolar.FourierSquare
public import Dipolar.LineSeries

/-!
# Reducing a Fourier edge to a mixture of rational functions

The two choices of the fixed angle give the ordinary and staggered
kernels. Absolute summability permits the same rearrangement for both.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.PlaneKernel Dipolar.PhysicalMix Dipolar.LineSeries Dipolar.AngularProduct
open Dipolar.FourierSquare
namespace Dipolar.EdgeSeries

def angle (alt : Bool) : ℝ := if alt then π else 0
def delta (x y : ℝ) (n : ℕ) := cos (n*x) - cos (n*y)
def axis (alt : Bool) (x y : ℝ) (a : Site) :=
  interaction a * (mode x (angle alt) a - mode y (angle alt) a)

theorem bounded (x y : ℝ) (n : ℕ) : ‖delta x y n‖ ≤ 2 := by
  rw [delta,Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith only [abs_cos_le_one (n*x),abs_cos_le_one (n*y)])

theorem transverse (alt : Bool) (x y : ℝ) :
    dipole x (angle alt) - dipole y (angle alt) =
      ∑' n : ℕ, Periodization.kernel alt (n+1) * delta x y (n+1) := by
  have d : Summable (axis alt x y) := by
    unfold axis
    simp_rw [mul_sub]
    exact (FourierSquare.summable _ _).sub (FourierSquare.summable _ _)
  let f := fun i : ℤ => ∑' j, axis alt x y (i,j)
  have e (i : ℤ) : f (-i) = f i := by simp [f,axis,mode,even_left,neg_mul]
  have z : f 0 = 0 := by simp [f,axis,mode]
  have s : Summable f := d.prod
  have u : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have v : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have r := Summable.tsum_of_nat_of_neg (f := f) u v
  have a (j : ℤ) : cos (j*angle alt) = Periodization.mode alt j := by
    cases alt <;> simp [angle,Periodization.mode,cos_int_mul_pi]
  have h (n : ℕ) : f (↑(n+1:ℕ)) = Periodization.kernel alt (n+1) * delta x y (n+1) := by
    unfold f Periodization.kernel
    rw [← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [axis,mode,a,interaction,radiusSq,Nat.cast_add,Nat.cast_one,
      Wave.coefficient,Int.cast_add,Int.cast_one,Int.cast_natCast,delta]
    ring
  simp_rw [e,u.tsum_eq_zero_add,Int.natCast_zero,z,h] at r
  have t : dipole x (angle alt) - dipole y (angle alt) = (∑' a, axis alt x y a)/2 := by
    unfold axis dipole
    simp_rw [mul_sub]
    rw [(FourierSquare.summable _ _).tsum_sub (FourierSquare.summable _ _),sub_div]
  rw [t,d.tsum_prod]
  change (∑' i, f i)/2 = _
  rw [r]
  ring

def cosine (x : ℝ) (n : ℕ) := cos (n*x)
def line (r z : ℝ) := (z-r)/(1-2*r*z+r^2)

theorem cosine_sum {r : ℝ} (pr : 0 < r) (lt : r < 1) (x : ℝ) (k : ℕ) :
    Summable (fun n : ℕ => r^n * cosine x (n+k)) := by
  refine (summable_geometric_of_lt_one pr.le lt).of_norm_bounded fun n => ?_
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg pr.le _),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem recurrence (x : ℝ) (n : ℕ) :
    cosine x (n+2) = 2*cos x*cosine x (n+1) - cosine x n := by
  have a : (((n+2:ℕ):ℝ)*x) = ((n+1:ℕ):ℝ)*x + x := by push_cast; ring
  have b : (n:ℝ)*x = ((n+1:ℕ):ℝ)*x - x := by push_cast; ring
  unfold cosine
  rw [a,b,cos_add,cos_sub]
  ring

theorem denominator {r z : ℝ} (pr : 0 < r) (lt : r < 1) (h : z ≤ 1) :
    0 < 1-2*r*z+r^2 := by
  linarith only [sq_pos_of_pos (sub_pos.mpr lt),mul_le_mul_of_nonneg_left h pr.le]

theorem geometric {r : ℝ} (pr : 0 < r) (lt : r < 1) (x : ℝ) :
    generating (cosine x) r = line r (cos x) := by
  have a := cosine_sum pr lt x 0
  have b := cosine_sum pr lt x 1
  have u := a.tsum_eq_zero_add
  have v := b.tsum_eq_zero_add
  simp only [Nat.add_zero,pow_zero,one_mul,pow_succ' r, mul_assoc,tsum_mul_left,
    show cosine x 0 = 1 by simp [cosine]] at u
  have c : ∑' n : ℕ, r^n * cosine x (n+1+1) =
      2*cos x * (∑' n : ℕ, r^n * cosine x (n+1)) - ∑' n : ℕ, r^n * cosine x n := by
    simp only [Nat.add_zero] at a
    rw [← tsum_mul_left,← (b.mul_left _).tsum_sub a]
    refine tsum_congr fun i => ?_
    rw [show i+1+1 = i+2 by omega,recurrence]
    ring
  simp only [zero_add,pow_zero,one_mul,pow_succ' r,mul_assoc,tsum_mul_left,
    show cosine x 1 = cos x by simp [cosine],c] at v
  rw [generating,line,eq_div_iff (denominator pr lt (cos_le_one x)).ne']
  linear_combination v - r * u

theorem formula {r : ℝ} (pr : 0 < r) (lt : r < 1) (x y : ℝ) :
    generating (delta x y) r = line r (cos x) - line r (cos y) := by
  rw [← geometric pr lt,← geometric pr lt]
  unfold generating
  rw [← (cosine_sum pr lt x 1).tsum_sub (cosine_sum pr lt y 1)]
  exact tsum_congr fun n => mul_sub _ _ _

theorem restriction (alt : Bool) (x y : ℝ) :
    let f := fun p => amplitude alt p * (line (ratio alt p) (cos x) - line (ratio alt p) (cos y))
    Integrable f (law alt) ∧ dipole x (angle alt) - dipole y (angle alt) = ∫ p, f p ∂law alt := by
  intro f
  have e : measured alt (delta x y) =ᵐ[law alt] f := by
    filter_upwards [valid alt] with p h
    rw [measured,formula h.2.1 h.2.2]
  exact ⟨(measured_integrable alt (bounded x y)).congr e,
    (transverse alt x y).trans ((measured_integral alt (bounded x y)).symm.trans
      (integral_congr_ae e))⟩

end Dipolar.EdgeSeries
