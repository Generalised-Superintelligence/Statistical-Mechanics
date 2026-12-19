module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hilbert--Schmidt sums from rows of an operator

The representative of an L² element can have a different exceptional
set for each input. A countable Hilbert basis suffices to make the
pointwise Parseval identity simultaneous almost everywhere.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap
namespace Continuum.HilbertRows

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Rows (A : H →L[ℂ] Lp ℂ 2 ν) (k : Y → H) :=
  ∀ f, A f =ᵐ[ν] fun y => ⟪k y,f⟫_ℂ

theorem square (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  have t := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [L2.inner_def,← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at t
  simpa only [inner_self_eq_norm_sq] using t

theorem parseval (b : HilbertBasis ι ℂ H) (f : H) :
    HasSum (fun i => ‖⟪f,b i⟫_ℂ‖^2) (‖f‖^2) := by
  have h := ((b.hasSum_inner_mul_inner f f).mapL (RCLike.reCLM : ℂ →L[ℝ] ℝ))
  change HasSum _ (RCLike.re ⟪f,f⟫_ℂ) at h
  rw [inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i => ?_
  change _ = RCLike.re (⟪f,b i⟫_ℂ * ⟪b i,f⟫_ℂ)
  rw [← inner_conj_symm f (b i),mul_comm]
  rw [RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re,norm_inner_symm,inner_conj_symm]

theorem sum [Countable ι] (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] Lp ℂ 2 ν} {k : Y → H}
    (h : Rows A k) (j : Integrable (fun y => ‖k y‖^2) ν) :
    HasSum (fun i => ‖A (b i)‖^2) (∫ y, ‖k y‖^2 ∂ν) := by
  let F (i : ι) (y : Y) := ‖A (b i) y‖^2
  have m (i : ι) : AEStronglyMeasurable (F i) ν :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (A (b i)))).aestronglyMeasurable
  have p : ∀ᵐ y ∂ν, HasSum (fun i => F i y) (‖k y‖^2) := by
    filter_upwards [ae_all_iff.mpr (fun i => h (b i))] with y hy
    exact (parseval b (k y)).congr_fun fun i => by unfold F; rw [hy i]
  have w : Integrable (fun y => ∑' i, F i y) ν :=
    j.congr (p.mono fun _ u => u.tsum_eq.symm)
  have r := hasSum_integral_of_dominated_convergence (F := F) F m
    (fun i => ae_of_all ν fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
    (p.mono fun _ u => u.summable) w p
  exact r.congr_fun fun _ => (square _).symm

theorem countable [TopologicalSpace.SeparableSpace H] (b : HilbertBasis ι ℂ H) :
    Countable ι := by
  apply Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/2:ℝ))
    _ (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j h
  have v := norm_inner_le_norm (𝕜 := ℂ) (b i - b j) (b j)
  rw [inner_sub_left,b.orthonormal.inner_eq_zero h,inner_self_eq_norm_sq_to_K,
    b.orthonormal.norm_eq_one] at v
  norm_num at v
  exact Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith)

theorem gram [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (b : HilbertBasis ι ℂ H)
    {A : H →L[ℂ] Lp ℂ 2 ν} {k : Y → H} (h : Rows A k)
    (j : Integrable (fun y => ‖k y‖^2) ν) :
    HasSum (fun i => ⟪b i,adjoint A (A (b i))⟫_ℂ) (Complex.ofReal (∫ y, ‖k y‖^2 ∂ν)) := by
  let _ := countable b
  refine ((sum b h j).mapL Complex.ofRealCLM).congr_fun fun i => ?_
  rw [adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

end Continuum.HilbertRows
