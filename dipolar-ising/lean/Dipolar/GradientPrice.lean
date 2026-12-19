module

public import Dipolar.DifferenceMoment

/-!
# The square and its two differences in the stationary law

The same binomial filters that control the magnetization give the
two extra squared differences after removal of the alternating sign.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open Dipolar.PlaneKernel Dipolar.Torus Dipolar.SpectralDensity Dipolar.SpectralLaw
open Dipolar.SpectralGap Dipolar.PlaneEnergy Dipolar.Stationary Dipolar.Corners
open Dipolar.IntegerFilter
namespace Dipolar.GradientPrice

def mark (a : Site) := weight [a,east,north]
def increment (a : Site) (x : Config) := (total x + total (shift a x)) ^ 2 / 4
def reserved (t : Space) := 91/200 * square t + 47/1000 * (mark east t + mark north t)
def price (x : Config) := 241/1200 * penalty x + 47/4000 * (increment east x + increment north x)

@[fun_prop] theorem continuous_mark (a : Site) : Continuous (mark a) :=
  continuous_weight _

theorem expand (x : Config) : output [east,north] x = total x := by
  simp only [output,total,spin_shift,zero_add,add_comm north east]
  ring

@[fun_prop] theorem continuous_increment (a : Site) : Continuous (increment a) := by
  have e : increment a = fun x => output [a,east,north] x ^ 2 / 4 := by
    funext x
    simp only [increment,← expand,output]
  rw [e]
  fun_prop

@[fun_prop] theorem continuous_price : Continuous price := by unfold price; fun_prop

theorem nonnegative (x : Config) : 0 ≤ price x := by
  unfold price penalty increment
  positivity

theorem Fourier (t : Space) : reserved t ≤ ∑' a, interaction a * product a t := by
  obtain ⟨x,y,h⟩ := angles t
  have p (a : Site) : product a t = mixed a x y := by simp [SpectralGap.product,mixed,delta,h,sign_eq]
  simp_rw [p]
  refine le_trans (le_of_eq ?_) (DifferenceMoment.bound x y)
  simp only [reserved,mark,weight,square,east,north,h,DifferenceMoment.gradient,MixedSymbol.corner,
    Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,zero_add]
  ring

variable {ν : ProbabilityMeasure Space} {C : Site → ℝ}
variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem expectation (inv : Invariant μ) (p : Represents (pair μ) ν) (a : Site) :
    (∫ x, increment a x ∂μ) = 2 * ∫ t, mark a t ∂(ν : Measure Space) := by
  have k := covariance inv p [a,east,north] 0
  have e (x : Config) : cov [a,east,north] 0 x = 4 * increment a x := by
    simp only [cov,shift_zero,increment,← expand,output]
    ring
  simp only [e,integral_const_mul,IntegerFilter.moment,mode_zero,mul_one,List.length_cons,List.length_nil] at k
  unfold mark
  norm_num at k
  linarith only [k]

theorem integrated (c : Correlation C) (p : Represents C ν) :
    (∫ t, reserved t ∂(ν : Measure Space)) ≤ ∑' a, interaction a * excess C a := by
  have i := int_product ν
  have s := summable_norm ν
  have h : Continuous reserved := by unfold reserved square; fun_prop
  have a := h.integrable_of_hasCompactSupport (μ := (ν : Measure Space)) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono a (sum_integrable i s) Fourier).trans_eq ?_
  rw [← integral_tsum_of_summable_integral_norm i s]
  simp_rw [paired c p]
  have r := excess_sum c
  have rr : Summable (fun a => interaction (reflect a) * excess C (reflect a)) :=
    r.comp_injective reflect.injective
  rw [tsum_div_const,r.tsum_add rr]
  rw [reflect.tsum_eq (fun a => interaction a * excess C a)]
  ring

theorem mean (inv : Invariant μ) :
    (∫ x, price x ∂μ) + 2/75 * cost (pair μ) ≤ PlaneEnergy.residual (pair μ) := by
  obtain ⟨ν,p⟩ := exists_law (correlation inv)
  have u := integrated (correlation inv) p
  unfold reserved at u
  rw [PositiveFilters.integrated ν,integral_const_mul,integral_const_mul,
    PositiveFilters.integrated ν,square_eq p] at u
  · unfold price PlaneEnergy.residual
    rw [Corners.add,integral_const_mul,integral_const_mul,Corners.add,Corners.mean inv,
      expectation inv p,expectation inv p] <;> first | fun_prop | linarith only [u]
  all_goals fun_prop

theorem stationary {J : ℝ} {h : ℕ} (inv : Invariant μ) (w : LineGain.choice J h)
    (lo : J ≤ Moments.threshold) :
    (∫ x, price x ∂μ) ≤ energy μ J 0 - CheckerBound.reference J h := by
  have t : 0 ≤ ∫ x, CheckerBound.price J h x ∂μ := integral_nonneg (CheckerBound.price_nonneg w)
  have b := (CheckerBound.line_defect inv J false).1
  have d := (CheckerBound.line_defect inv J true).1
  have g : LineGain.gain J h ≤ 2/75 := by
    linarith only [LineGain.gain_bound lo h,StaggerBound.sharp_excess]
  have n : 0 ≤ cost (pair μ) := by
    rw [← Corners.mean inv]
    exact integral_nonneg fun _ => div_nonneg (sq_nonneg _) (by norm_num)
  have q := mul_le_mul_of_nonneg_right g n
  rw [physical inv,CheckerBound.reference]
  rw [CheckerBound.price_mean inv] at t
  unfold CheckerBound.defect at b d
  unfold LineGain.gain at q t ⊢
  linarith only [t,b,d,q,mean inv]

end Dipolar.GradientPrice
