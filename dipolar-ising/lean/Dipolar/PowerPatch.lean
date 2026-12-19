module

public import Dipolar.PowerGibbs
public import Dipolar.PatchBoundary

/-!
# Comparing a local ground state with arbitrary invariant laws
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.TiledSquare Dipolar.FiniteChange Dipolar.OpenPairs Dipolar.PatchBoundary
open Dipolar.OpenHamiltonian (weighted)
namespace Dipolar.PowerPatch

variable (R : Exponent)

def density (n : ℕ) (x : Config) (J : ℝ) :=
  (∑' a, R.coupling J a * openPair n x a) / 2

def error (J : ℝ) (n : ℕ) := (∑' a, ‖R.coupling J a‖ * missing n a) / 2

theorem envelope (J : ℝ) (n : ℕ) (a : Site) :
    ‖‖R.coupling J a‖ * missing n a‖ ≤ ‖R.coupling J a‖ := by
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (bounds n a).1)]
  exact mul_le_of_le_one_right (norm_nonneg _) (bounds n a).2

theorem tends_to_zero (J : ℝ) : Tendsto (error R J) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun n a => ‖R.coupling J a‖ * missing n a)
    (g := fun _ => (0:ℝ)) (R.coupling_sum J).norm
    (fun a => by simpa using (vanishes a).const_mul ‖R.coupling J a‖)
    (Eventually.of_forall fun n a => envelope R J n a)
  unfold error
  simpa only [tsum_zero,zero_div] using h.div_const 2

theorem estimate (J : ℝ) (n : ℕ) (x y : Config) :
    R.difference J (SpectralLaw.box n) x (paste n x y) / area n ≤
      density R n y J - density R n x J + 4 * error R J n := by
  have r := (R.converges J (SpectralLaw.box n) x (paste n x y)).div_const (area n)
  have f (v : Config) := weighted (R.coupling_sum J) (OpenPairs.bounded n v)
  have b : Summable (fun a => ‖R.coupling J a‖ * missing n a) :=
    (R.coupling_sum J).norm.of_norm_bounded (envelope R J n)
  have p := r.sub ((f y).sub (f x))
  have d (a : Site) : ‖R.coupling J a * loss (SpectralLaw.box n) x (paste n x y) a / area n -
      (R.coupling J a * openPair n y a - R.coupling J a * openPair n x a)‖ ≤
      4 * (‖R.coupling J a‖ * missing n a) := by
    rw [mul_div_assoc,← mul_sub,← mul_sub,norm_mul,mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (displacement n x y a) (norm_nonneg _)
  have e := le_trans (norm_tsum_le_tsum_norm p.norm)
    (p.norm.tsum_le_tsum d (b.mul_left 4))
  rw [r.tsum_sub ((f y).sub (f x)),(f y).tsum_sub (f x),tsum_div_const,tsum_mul_left,
    Real.norm_eq_abs] at e
  rw [Exponent.difference,div_right_comm,density,density,error]
  linarith only [(le_abs_self _).trans e]

variable {μ ν : Measure Config} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem means (inv : Invariant μ) (J : ℝ) (n : ℕ) :
    Integrable (fun x => density R n x J) μ ∧
    (∫ x, density R n x J ∂μ) =
      (∑' a, R.coupling J a * ((1 - missing n a) * pair μ a)) / 2 := by
  let f := fun a x => R.coupling J a * openPair n x a
  have i (a : Site) : Integrable (f a) μ :=
    (Corners.integrable (continuous_openPair n a)).const_mul _
  have r : Summable (fun a => ∫ x, ‖f a x‖ ∂μ) := by
    refine (R.coupling_sum J).norm.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun a => ?_
    refine le_trans (integral_mono (i a).norm (integrable_const ‖R.coupling J a‖)
      (fun x => ?_)) (by simp)
    unfold f
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (OpenPairs.bounded n x a)
  have t : Integrable (fun x => (∑' a, f a x) / 2) μ :=
    (PlaneKernel.sum_integrable i r).div_const _
  refine ⟨t,?_⟩
  change (∫ x, (∑' a, f a x) / 2 ∂μ) = _
  rw [integral_div,← integral_tsum_of_summable_integral_norm i r]
  simp_rw [f,integral_const_mul,MeanSquare.mean_pair inv]

theorem limit (inv : Invariant μ) (J : ℝ) :
    Tendsto (fun n => ∫ x, density R n x J ∂μ) atTop (𝓝 (R.bulk (pair μ) J)) := by
  simp_rw [(means R inv J _).2,PowerGibbs.series R inv]
  apply Tendsto.div_const
  refine tendsto_tsum_of_dominated_convergence (R.coupling_sum J).norm ?_ ?_
  · intro a
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub (vanishes a)).mul_const
      (pair μ a)).const_mul (R.coupling J a)
  refine Eventually.of_forall fun n a => ?_
  have c := SpectralGap.bound_one (correlation inv) a
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (bounds n a).2)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_right (sub_nonneg.mpr (bounds n a).2) c).trans
      (sub_le_self _ (bounds n a).1))

theorem minimum (J : ℝ) (u : Invariant μ) (v : Invariant ν)
    (h : ∀ᵐ x ∂μ, ∀ F y, Agrees F x y → 0 ≤ R.difference J F x y) :
    R.bulk (pair μ) J ≤ R.bulk (pair ν) J := by
  have w (n : ℕ) : (∫ x, density R n x J ∂μ) ≤
      (∫ y, density R n y J ∂ν) + 4 * error R J n := by
    have k (y : Config) : (∫ x, density R n x J ∂μ) ≤ density R n y J + 4 * error R J n := by
      have d : ∀ᵐ x ∂μ, density R n x J ≤ density R n y J + 4 * error R J n := by
        filter_upwards [h] with x b
        have e := (div_nonneg (b _ _ (PatchBoundary.agrees n x y)) (area_pos n).le).trans
          (estimate R J n x y)
        linarith
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono_ae (means R u J n).1 (integrable_const _) d
    have e := integral_mono (μ := ν) (integrable_const _)
      ((means R v J n).1.add (integrable_const _)) k
    simpa only [Pi.add_apply,integral_add (means R v J n).1 (integrable_const _),integral_const,
      probReal_univ,one_smul] using e
  simpa only [mul_zero,add_zero] using le_of_tendsto_of_tendsto (limit R u J)
    ((limit R v J).add ((tends_to_zero R J).const_mul 4)) (Eventually.of_forall w)

end Dipolar.PowerPatch
