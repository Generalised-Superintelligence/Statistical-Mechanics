module

public import Dipolar.EdgeMinorant
public import Dipolar.HeatAverage

/-!
# The dipolar Fourier square

The diagonal term at displacement zero is absent. Subtract before
integrating so that the constant Gaussian mode cancels identically.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.AngularProduct
open Dipolar.PlaneKernel
namespace Dipolar.FourierSquare

def mode (x y : ℝ) (a : Site) := cos (a.1*x) * cos (a.2*y)
def dipole (x y : ℝ) := (∑' a, interaction a * mode x y a) / 2
def heat (x y : ℝ) (a : Site) (s : ℝ) := exp (-(radiusSq a * s)) * mode x y a
def piece (x y u v : ℝ) (a : Site) (s : ℝ) :=
  density s * exp (-(radiusSq a * s)) * (mode x y a - mode u v a)
def difference (x y u v : ℝ) (s : ℝ) := ∑' a, piece x y u v a s

theorem bound (x y : ℝ) (a : Site) : ‖mode x y a‖ ≤ 1 := by
  rw [mode,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)

theorem summable (x y : ℝ) : Summable (fun a => interaction a * mode x y a) :=
  SpectralGap.abs_sum (bound x y)

theorem swap (x y : ℝ) : dipole x y = dipole y x := by
  rw [dipole,dipole,← (Equiv.prodComm ℤ ℤ).tsum_eq (fun a => interaction a * mode y x a)]
  congr 1
  apply tsum_congr
  intro a
  simp only [Equiv.prodComm_apply,Prod.swap,PlaneKernel.swap a.1 a.2,mode]
  ring

theorem int_piece (x y u v : ℝ) (a : Site) : IntegrableOn (piece x y u v a) (Ioi 0) := by
  by_cases h : a = (0,0)
  · unfold piece; simp [h,mode,IntegrableOn]
  exact (radial_int h).mul_const _

theorem val_piece (x y u v : ℝ) (a : Site) :
    (∫ s in Ioi 0, piece x y u v a s) = interaction a * (mode x y a - mode u v a) := by
  by_cases h : a = (0,0)
  · simp [piece,h,mode]
  rw [← radial_eq h,← integral_mul_const]
  rfl

theorem norm_series (x y u v : ℝ) :
    Summable (fun a => ∫ s in Ioi 0, ‖piece x y u v a s‖) := by
  refine (PlaneKernel.summable.mul_right 2).of_nonneg_of_le (fun _ => integral_nonneg fun _ =>
    norm_nonneg _) fun a => ?_
  by_cases h : a = (0,0)
  · simp [h,piece,mode,origin]
  rw [← radial_eq h,← integral_mul_const]
  refine integral_mono_ae (int_piece x y u v a).norm ((radial_int h).mul_const _) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have b := mul_nonneg (density_nn hs) (exp_pos (-(radiusSq a * s))).le
  rw [piece,norm_mul,Real.norm_of_nonneg b]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (by linarith only [bound x y a,bound u v a])) b

theorem integrable (x y u v : ℝ) : IntegrableOn (difference x y u v) (Ioi 0) :=
  sum_integrable (int_piece x y u v) (norm_series x y u v)

theorem integrated (x y u v : ℝ) :
    (∫ s in Ioi 0, difference x y u v s) = 2*(dipole x y - dipole u v) := by
  unfold difference
  rw [← integral_tsum_of_summable_integral_norm (int_piece x y u v) (norm_series x y u v)]
  simp only [val_piece,mul_sub,dipole]
  rw [(summable x y).tsum_sub (summable u v)]
  ring

theorem heat_sum {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    HasSum (fun a => heat x y a s) (theta (exp (-s)) x * theta (exp (-s)) y) := by
  have g := gaussian_sum (exp_pos (-s)) (exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have a := cosine_sum g (fun k => k*x)
  have b := cosine_sum g (fun k => k*y)
  have t : Summable (fun a => heat x y a s) := by
    refine (HeatAverage.kernel_sum hs).of_norm_bounded fun a => ?_
    rw [heat,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le (bound _ _ _)
  refine (show ∑' a, heat x y a s = theta (exp (-s)) x * theta (exp (-s)) y from ?_) ▸ t.hasSum
  rw [theta,theta,tsum_mul_tsum_of_summable_norm a.norm b.norm]
  refine tsum_congr fun k => ?_
  rw [heat,mode,radiusSq,add_mul,neg_add,exp_add,MixedSymbol.gaussian_exp,MixedSymbol.gaussian_exp]
  ring

theorem factorization {s : ℝ} (hs : 0 < s) (x y u v : ℝ) :
    difference x y u v s = density s * (theta (exp (-s)) x * theta (exp (-s)) y -
      theta (exp (-s)) u * theta (exp (-s)) v) := by
  have h := ((heat_sum hs x y).sub (heat_sum hs u v)).mul_left (density s)
  rw [← h.tsum_eq,difference]
  apply tsum_congr
  intro a
  simp only [piece,heat]
  ring

theorem edge {x y u v : ℝ} (eq : coord x + coord y = coord u + coord v)
    (h : 0 ≤ gap x y u v) :
    dipole u v + 82/100 * gap x y u v ≤ dipole x y := by
  obtain ⟨i,c⟩ := EdgeMinorant.integrated
  have e : (∫ s in Ioi 0, density s * EdgeMinorant.floorPoly (exp (-s))) *
      (2 * gap x y u v) ≤ 2*(dipole x y-dipole u v) := by
    rw [← integral_mul_const,← integrated]
    refine integral_mono_ae (i.mul_const _) (integrable x y u v) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [factorization hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (EdgeMinorant.compare (exp_pos _)
      (exp_lt_one_iff.mpr (neg_neg_of_pos hs)) eq h) (density_nn hs)
  linarith only [e,mul_le_mul_of_nonneg_right c.le h]

end Dipolar.FourierSquare
