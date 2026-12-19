module

public import Continuum.VarianceBudget

/-!
# A uniform entropy modulus in terms of rank-one expansions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
namespace Continuum.EntropyBudget

universe u
variable {α q K M : ℝ}

def Controlled (α q K : ℝ) :=
  ∀ {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ}, Tails μ g q 2 →
    ‖coefficient μ g (Renyi.entropy α)‖ ≤ K

theorem estimate {μ : Measure ℝ} {g : ℝ → ℂ} (p : Tails μ g q 2)
    {z : ℝ} (d : -1 < z) : ‖coefficient μ g (test z)‖ ≤ 2*price z^(2:ℝ) := by
  rw [Real.rpow_two,mul_comm]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (LogResolvent.mass p) (sq_nonneg (price z)))
  rw [← integral_const_mul]
  refine integral_mono_ae (LogResolvent.test_finite p d).norm
    (p.integrable.norm.const_mul _) ?_
  filter_upwards [p.supported] with x k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,RealResolvent.derivative d k]
  have j := RealResolvent.positive d k
  rw [abs_of_pos (by positivity),one_div,← inv_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (LogResolvent.inverse d k) _) (norm_nonneg _)

theorem control (h : 0 < α) : ∃ q ∈ Ioo (0:ℝ) 1, ∃ K, 0 ≤ K ∧ Controlled α q K := by
  obtain ⟨q,p,w⟩ := RealResolvent.reduction h
  obtain ⟨η,K,_,s,b⟩ := w 1 2 2 2 zero_lt_one (by norm_num) (by norm_num)
  refine ⟨q,p,K,s,?_⟩
  intro μ _ g u
  have j := (b zero_lt_one u (fun _ t => by simpa only [Real.one_rpow,mul_one] using estimate u t)).2
  simpa only [Real.one_rpow,mul_one] using j

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →L[ℂ] H} {F G : Functional}

theorem bound (h : 0 < α) (a : q ∈ Ioo (0:ℝ) 1) (w : Controlled α q K)
    (x : Represents A F) (y : Represents B G) (p : Cost (A-B) q M) :
    |F (Renyi.entropy α)-G (Renyi.entropy α)| ≤ K*M := by
  have pos := RankBound.nonneg p
  obtain ⟨s,u,l⟩ := x
  obtain ⟨t,v,m⟩ := y
  obtain ⟨ι,c,f,g,d,k,o⟩ := p
  have b (r : ℝ) (j : M < r) : |F (Renyi.entropy α)-G (Renyi.entropy α)| ≤ K*r := by
    have e := pos.trans_lt j
    have z : |r⁻¹| * (2*∑' i, c i^q) ≤ 2 := by
      rw [abs_of_pos (by positivity),inv_mul_le_iff₀ e]
      linarith
    have q₀ := w (RankShift.tails s t r⁻¹ d a.1 a.2.le k z)
    rw [(RankShift.entropy s t r⁻¹ u v h).2,Complex.norm_real,Real.norm_eq_abs,RankShift.difference,
      l _ (CutTrace.entropy h),m _ (CutTrace.entropy h),abs_mul,abs_of_pos (by positivity),
      inv_mul_le_iff₀ e,mul_comm r] at q₀
    exact q₀
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_nhds.mul (show Tendsto id (𝓝[>] M) (𝓝 M) from nhdsWithin_le_nhds))
    (eventually_mem_nhdsWithin.mono b)

end Continuum.EntropyBudget
