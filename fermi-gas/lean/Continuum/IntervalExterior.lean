module

public import Continuum.IntervalTransport
public import Continuum.BandEnergy
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Exterior trace on expanding intervals

As a bounded spatial window exhausts the real line, its compression
of the Fourier projection converges strongly to the identity on
the fixed frequency window. A trace against a fixed summable spectral
weight has the corresponding limit.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Classical FourierTransform Pointwise
open Continuum.Band (Window Dom kernel)
open Continuum.IntervalShells (segment)
open Continuum.RoundWindow (reference)
open Continuum.SignedDuality (weightOf spec)
open Continuum.IntervalTransport (sample)
open Continuum.ResolventPath (res)
open Continuum.PhaseModulation (value)
namespace Continuum.IntervalExterior

def expanding (r s : ℝ) := segment (-s) (2*r+s)

theorem whole_integrable (Γ : Window ℝ) (f : Dom Γ) :
    Integrable (fun x : ℝ => ‖value f x‖^2) := by
  have a := FourierContraction.integrable Γ.measurable (Band.finite Γ) f
  have b := FourierContraction.square Γ.measurable f
  have m := Plancherel.square a b
  have i := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  change Integrable (fun x => ‖FiniteKernel.pair (volume.restrict Γ.region) FourierRows.wave f x‖^2)
  simp only [FourierContraction.identity Γ.measurable,norm_mul,mul_pow]
  exact (i.comp_smul (by positivity : (2*Real.pi)⁻¹ ≠ 0)).const_mul _

theorem whole_energy (Γ : Window ℝ) (f : Dom Γ) :
    (∫ x : ℝ, ‖value f x‖^2) = ‖f‖^2 :=
  FourierContraction.full_energy Γ.measurable (Band.finite Γ) f

theorem integral_limit (Γ : Window ℝ) (r : ℝ) (f : Dom Γ) :
    Tendsto (fun s : ℝ => ∫ x in (expanding r s).region, ‖value f x‖^2)
      atTop (𝓝 (‖f‖^2)) := by
  let g (x : ℝ) := ‖value f x‖^2
  let F (s : ℝ) := ((expanding r s).region).indicator g
  have ig : Integrable g := whole_integrable Γ f
  have hl := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := F) (f := g) g
    (Eventually.of_forall fun s => ig.aestronglyMeasurable.indicator (expanding r s).measurable)
    (Eventually.of_forall fun s => ae_of_all _ fun x => by
      by_cases h : x ∈ (expanding r s).region
      · simp only [F,indicator_of_mem h,Real.norm_eq_abs]
        rw [abs_of_nonneg (show 0 ≤ g x from sq_nonneg _)]
      · simp only [F,indicator_of_notMem h,norm_zero,g]; positivity)
    ig (ae_of_all _ fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (-x) (x-2*r+1))] with s hs
      have h : x ∈ (expanding r s).region := by
        change x ∈ Ico (-s) (2*r+s)
        exact ⟨by linarith [le_max_left (-x) (x-2*r+1)],by linarith [le_max_right (-x) (x-2*r+1)]⟩
      exact (indicator_of_mem h g).symm)
  rw [show (∫ x, g x) = ‖f‖^2 from whole_energy Γ f] at hl
  exact hl.congr' (Eventually.of_forall fun s => integral_indicator (expanding r s).measurable)

theorem strong_limit (Γ : Window ℝ) (r : ℝ) (f : Dom Γ) :
    Tendsto (fun s : ℝ => kernel Γ (expanding r s) f) atTop (𝓝 f) := by
  have t := (tendsto_const_nhds (x := ‖f‖^2)).sub (integral_limit Γ r f)
  rw [sub_self] at t
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [t.eventually (gt_mem_nhds (pow_pos hp 2))] with s hs
  rw [dist_eq_norm]
  change ‖f‖^2 - (∫ p in (expanding r s).region, ‖value f p‖^2) < ε^2 at hs
  have w := (BandEnergy.missing Γ (expanding r s) f).trans_lt hs
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hp.le h 2)) w

/-- A fixed trace weight tests the strongly convergent bounded compressions,
even after applying an arbitrary fixed bounded operator on the left. -/
theorem trace_limit (Γ D : Window ℝ) (r : ℝ) (R : Dom Γ →L[ℂ] Dom Γ) :
    Tendsto (fun s : ℝ => weightOf D Γ (R * kernel Γ (expanding r s)))
      atTop (𝓝 (weightOf D Γ R)) := by
  let S := spec D Γ
  let F (s : ℝ) (i : S.I) :=
    (S.level i : ℂ) * ⟪S.basis i,R (kernel Γ (expanding r s) (S.basis i))⟫_ℂ
  let g (i : S.I) := (S.level i : ℂ) * ⟪S.basis i,R (S.basis i)⟫_ℂ
  have bound (s : ℝ) (i : S.I) : ‖F s i‖ ≤ S.level i * ‖R‖ := by
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (S.positive i)]
    apply mul_le_mul_of_nonneg_left _ (S.positive i)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [S.basis.orthonormal.norm_eq_one,one_mul]
    refine (R.le_opNorm _).trans ?_
    have b := BandEnergy.contract Γ (expanding r s) (S.basis i)
    rw [S.basis.orthonormal.norm_eq_one] at b
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq (mul_one _)
  have lim (i : S.I) : Tendsto (fun s : ℝ => F s i) atTop (𝓝 (g i)) :=
    ((innerSL ℂ (S.basis i)).continuous.tendsto _ |>.comp
      (R.continuous.tendsto _ |>.comp (strong_limit Γ r (S.basis i)))).const_mul _
  have v := tendsto_tsum_of_dominated_convergence
    (S.finite.mul_right ‖R‖) lim (Eventually.of_forall bound)
  change Tendsto (fun s : ℝ => ∑' i, F s i) atTop (𝓝 (∑' i, g i)) at v
  rw [show (∑' i, g i) = weightOf D Γ R from (TraceWeight.value S R).tsum_eq] at v
  exact v.congr' (Eventually.of_forall fun s =>
    (TraceWeight.value S (R * kernel Γ (expanding r s))).tsum_eq)

/-- Difference between the untilted and tilted responses of a fixed
interval D, observed on X. -/
def V (X D : Window ℝ) (z : ℝ) :=
  sample D X (reference ℝ) 0 - sample D X (reference ℝ) z

theorem difference (X D : Window ℝ) {z : ℝ} (h : -1 < z) :
    V X D z = (z:ℂ) * weightOf D (reference ℝ)
      (res (z • kernel (reference ℝ) D) * kernel (reference ℝ) X) := by
  let Γ := reference ℝ
  let A := kernel Γ D
  let R := res (z • A)
  have inv := Ring.mul_inverse_cancel (1 + z • A)
    (PencilBound.invertible (SignedDuality.effect D Γ) h)
  change (1 + z • A) * R = 1 at inv
  rw [add_mul,one_mul] at inv
  have identity : 1 - R = z • (A * R) := by
    calc
      _ = (R + (z • A) * R) - R := by rw [inv]
      _ = (z • A) * R := by abel
      _ = z • (A * R) := by
        apply ContinuousLinearMap.ext
        intro x
        rfl
  have base : res ((0:ℝ) • A) = 1 := by
    rw [show (0:ℝ) • A = 0 from zero_smul ℝ A,res,add_zero,Ring.inverse_one]
  change weightOf X Γ (res ((0:ℝ) • A)) - weightOf X Γ R = _
  rw [base,← map_sub,identity]
  have sm : z • (A * R) = (z:ℂ) • (A * R) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply,smul_apply]
    exact (Complex.coe_smul z _).symm
  rw [sm,map_smul,smul_eq_mul]
  congr 1
  simpa only [one_mul,mul_one] using
    (TraceWeight.cyclic (SignedDuality.represents X Γ) (SignedDuality.represents D Γ) 1 R)

theorem limit (r : ℝ) {z : ℝ} (h : -1 < z) :
    Tendsto (fun s : ℝ => V (segment (-s) (2*r+s)) (segment 0 (2*r)) z)
      atTop (𝓝 ((z:ℂ) * sample (segment 0 (2*r)) (segment 0 (2*r)) (reference ℝ) z)) := by
  have b := (trace_limit (reference ℝ) (segment 0 (2*r)) r
    (res (z • kernel (reference ℝ) (segment 0 (2*r))))).const_mul (z:ℂ)
  exact b.congr' (Eventually.of_forall fun s => (difference (expanding r s) (segment 0 (2*r)) h).symm)

end Continuum.IntervalExterior
