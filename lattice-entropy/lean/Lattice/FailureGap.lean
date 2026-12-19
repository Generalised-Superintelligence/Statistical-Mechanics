module

public import Lattice.Failure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An explicit separation of the two lattice entropy limits
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Real
open scoped Classical RealInnerProductSpace
open Lattice.BadDisk Lattice.Crystal Lattice.Symbol Lattice.ColdFrame
open Lattice.BadUniversal (gap)
open Lattice.Failure (occupied)
namespace Lattice.FailureGap

/-- Integrating in polar coordinates gives the second radial moment. -/
theorem moment : (∫ k in Atoms.region disk, ‖k‖^2) = π * radius^4 / 2 := by
  let f := (Iio radius).indicator (fun r : ℝ => r^2)
  have e : (fun k : Space => f ‖k‖) =
      (Atoms.region disk).indicator (fun k : Space => ‖k‖^2) := by
    funext k
    simp [f,indicator,region_ball,mem_ball]
  have h : (fun y : ℝ => y • f y) = (Iio radius).indicator (fun y : ℝ => y^3) := by
    funext y
    simp only [smul_eq_mul,f,indicator]
    split <;> ring
  rw [← integral_indicator (by rw [region_ball];exact measurableSet_ball),← e,
    integral_fun_norm_addHaar volume f]
  have vol : volume.real (ball (0 : Space) 1) = π := by
    simp [Measure.real,ENNReal.toReal_ofReal Real.pi_pos.le]
  have dim : Module.finrank ℝ Space = 2 := by simp [Space]
  rw [dim,vol,show 2-1=1 by decide]
  simp only [pow_one]
  rw [h,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le radius_pos.le,integral_pow]
  norm_num
  ring

theorem area : volume.real (Atoms.region disk) = radius^2 * π := by
  rw [region_ball,Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal radius_pos.le,ENNReal.toReal_ofReal Real.pi_pos.le]

def wave (i : Fin 2) (k : Space) := Real.cos (2*π*k i)

theorem wave_int (i : Fin 2) : IntegrableOn (wave i) (Atoms.region disk) := by
  refine IntegrableOn.of_bound ?_ ?_ 1 (ae_of_all _ fun k => ?_)
  · rw [region_ball]
    exact measure_ball_lt_top
  · have h : Continuous (wave i) := by unfold wave; fun_prop
    exact h.aestronglyMeasurable
  · rw [wave,Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

theorem symmetric : (∫ k in Atoms.region disk, wave 0 k) =
    ∫ k in Atoms.region disk, wave 1 k := by
  have h := coordinateSwap_integral (wave 0)
  simp only [wave,coordinateSwap_zero] at h
  exact h.symm

theorem first_coefficient :
    (coeff (filled occupied) horizontal).re = ∫ k in Atoms.region disk, wave 0 k := by
  have hs : disk ⊆ Wrapped.cell origin := Momentum.inside interior (by norm_num)
  rw [occupied,ColdFrame.coeff_wave opened.measurableSet bounded hs]
  let W := window opened.measurableSet bounded
  let f := phaseAt (latticeCast horizontal)
  have hf : Integrable f (volume.restrict W.region) := by
    refine IntegrableOn.of_bound (Continuum.Band.finite W) ?_ 1 ?_
    · have hc : Continuous f := by
        unfold f ColdFrame.phaseAt Continuum.FourierRows.phase
        fun_prop
      exact hc.aestronglyMeasurable
    · exact ae_of_all _ fun k => (phaseAt_norm _ _).le
  change RCLike.re (∫ k in W.region, f k) = _
  rw [← integral_re hf]
  exact integral_congr_ae (ae_of_all _ fun k => horizontal_phase k)

/-- Average the quadratic lower bound for cosine over the two axes.
The disk's mean squared angular coordinate is 1/4. -/
theorem coefficient_bound : 7/(32*π) ≤ (coeff (filled occupied) horizontal).re := by
  have hi : IntegrableOn (fun k : Space => ‖k‖^2) (Atoms.region disk) := by
    rw [region_ball]
    exact (show Continuous (fun k : Space => ‖k‖^2) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 radius) |>.mono_set ball_subset_closedBall
  have hc : IntegrableOn (fun _ : Space => (2:ℝ)) (Atoms.region disk) :=
    integrableOn_const (by rw [region_ball];exact measure_ball_lt_top.ne)
  have h (k : Space) : 2 - (2*π)^2/2 * ‖k‖^2 ≤ wave 0 k + wave 1 k := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    unfold wave
    linarith only [Real.one_sub_sq_div_two_le_cos (x := 2*π*k 0),
      Real.one_sub_sq_div_two_le_cos (x := 2*π*k 1)]
  have b := integral_mono (μ := volume.restrict (Atoms.region disk))
    (f := fun k : Space => 2 - (2*π)^2/2 * ‖k‖^2)
    (g := fun k => wave 0 k + wave 1 k)
    (Integrable.sub hc (hi.const_mul ((2*π)^2/2))) (Integrable.add (wave_int 0) (wave_int 1)) h
  rw [integral_sub hc (hi.const_mul ((2*π)^2/2)),setIntegral_const,smul_eq_mul,area,integral_const_mul,
    moment,integral_add (wave_int 0) (wave_int 1),← symmetric] at b
  rw [first_coefficient]
  have e : radius^2 * π * 2 - (2*π)^2/2 * (π * radius^4 / 2) = 2 * (7/(32*π)) := by
    unfold radius
    field_simp
    ring
  linarith only [b,e]

/-- Both limits in Theorem 3 use the same separation, independently
of the Rényi order. The lower bound is rational. -/
theorem lower : 3/12500 < gap occupied := by
  have h : 0 < 7/(32*π) := by positivity
  have x := pow_le_pow_left₀ h.le coefficient_bound 2
  have b : 3/12500 < (7/(32*π))^2/20 := by
    have p := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 2 ≠ 0)
    field_simp
    linarith only [p]
  refine b.trans_le (div_le_div_of_nonneg_right (x.trans ?_) (by norm_num))
  change _ ≤ Complex.normSq _
  rw [Complex.normSq_apply]
  nlinarith

#print axioms lower

open Filter Topology
open Lattice.BadLimits (corrected)
open Lattice.BadUniversal (Statistic)
open Lattice.BadAlternation (X)
open Lattice.ConvexSample (sites)
open Lattice.Atoms (region)

/-- Arbitrarily large samples violate any proposed logarithm and
constant fitted at the fixed phase. -/
def Obstruction {D : Set X} (bd : Bornology.IsBounded D) (q : Statistic) :=
  ∀ a b : ℝ, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
    3/25000 < |q (sites bd (n:ℝ) 0) / (n:ℝ) - (a * log (n:ℝ) + b)|

theorem slope {y : ℕ → ℝ} {N : ℕ → ℕ} {c t b : ℝ}
    (hn : StrictMono N) (v : Tendsto (y ∘ N) atTop (𝓝 c))
    (e : ∀ᶠ n in atTop, |y n + t * log (n:ℝ) - b| ≤ 3/25000) : t = 0 := by
  by_contra ht
  have p := abs_pos.mpr ht
  have g : Tendsto (fun i => log (N i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop)
  have small := v.eventually (Metric.ball_mem_nhds c zero_lt_one)
  have big := g.eventually (eventually_gt_atTop ((|b-c|+2)/|t|))
  obtain ⟨i,a,r,k⟩ := (big.and (small.and (hn.tendsto_atTop.eventually e))).exists
  change (|b-c|+2)/|t| < log (N i:ℝ) at a
  have pos := lt_trans (by positivity : 0 < (|b-c|+2)/|t|) a
  change y (N i) ∈ ball c 1 at r
  rw [mem_ball,Real.dist_eq,abs_lt] at r
  have ub : |t * log (N i:ℝ)| ≤ |b-c|+2 := by
    rw [abs_le] at k ⊢
    constructor <;> linarith only [r.1,r.2,k.1,k.2,le_abs_self (b-c),neg_le_abs (b-c)]
  rw [abs_mul,abs_of_pos pos,mul_comm] at ub
  exact (not_lt.mpr ub) ((div_lt_iff₀ p).mp a)

theorem obstruction {D : Set X} {bd : Bornology.IsBounded D} {q : Statistic} {N M : ℕ → ℕ}
    {c s : ℝ} (hn : StrictMono N) (hm : StrictMono M)
    (v : Failure.Separated N M (corrected bd q s) c) : Obstruction bd q := by
  intro a b K
  by_contra! e
  obtain ⟨u,⟨d,h,w⟩,_⟩ := v
  have z : ∀ᶠ n : ℕ in atTop,
      |corrected bd q s n + (s-a)*log (n:ℝ) - b| ≤ 3/25000 := by
    filter_upwards [eventually_ge_atTop K] with n hn'
    convert e n hn' using 2
    unfold corrected
    ring
  have eq := slope hn u z
  simp only [eq,zero_mul,add_zero] at z
  have c0 := le_of_tendsto ((u.sub_const b).abs) (hn.tendsto_atTop.eventually z)
  have d0 := le_of_tendsto ((w.sub_const b).abs) (hm.tendsto_atTop.eventually z)
  linarith only [lower,h,(abs_le.mp c0).1,(abs_le.mp d0).2]

/-- One smooth connected cut rules out every pair of fitted coefficients.
The same cut works for the variance and for every positive Rényi order. -/
theorem robust :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Continuum.GraphWindow.Smooth (region D) ∧ BadWindow.SmoothInfinite (region D) ∧
      Obstruction bd Failure.varianceTrace ∧
      ∀ α : ℝ, 0 < α → Obstruction bd (Failure.entropyTrace α) := by
  obtain ⟨D,bd,op,conn,sm,si,_,_,hn,hm,_,_,_,_,_,u,v⟩ := Failure.theorem_three
  exact ⟨D,bd,op,conn,sm,si,obstruction hn hm u,fun α p => obstruction hn hm (v α p)⟩

#print axioms robust

end Lattice.FailureGap
