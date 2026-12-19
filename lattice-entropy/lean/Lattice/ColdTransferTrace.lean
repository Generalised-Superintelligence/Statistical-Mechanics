module

public import Lattice.ColdTransferPolynomial

/-!
# A trace-difference bound from the weighted derivative error
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum
open Continuum.SpectrumCount (domain)
open Continuum.ResolventWeight (weight)
open Continuum.ShiftIntegral (coefficient)
open scoped Classical
namespace Lattice.ColdTransfer

theorem polynomial_test (P : Polynomial ℝ) (hP : P.eval 0 = 0) : SpectrumTrace.Test P.eval :=
  ⟨hP,P.continuous.continuousOn,fun x _ => (P.hasDerivAt x).differentiableAt⟩

theorem polynomial_derivative_bounded (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (0:ℝ) 1, |deriv P.eval t| ≤ C := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one))
    ((continuous_abs.comp P.derivative.continuous).continuousOn)
  exact ⟨|P.derivative.eval x|,abs_nonneg _,fun t ht => by
    rw [P.deriv]
    exact hmax (Ioo_subset_Icc_self ht)⟩

theorem polynomial_finite {ι : Type*} {e : ι → ℝ} (hs : Summable e)
    (he : ∀ i, e i ∈ Icc (0:ℝ) 1) (P : Polynomial ℝ) : SpectrumTrace.Finite e P.eval := by
  obtain ⟨C,_,hC⟩ := polynomial_derivative_bounded P
  exact LogResolvent.finite (TraceTests.ordinary hs he) hC

universe u
theorem polynomial_profile (P : Polynomial ℝ) (hP : P.eval 0 = 0) : CutTrace.Profile.{u} P.eval := by
  refine ⟨hP,?_⟩
  intro ι e hE hLight
  have hs := AmbientTrace.summable hLight
  exact (SpectrumTrace.sum hs hE (polynomial_test P hP) (polynomial_finite hs hE P)).summable

theorem coefficient_comparison {μ : Measure ℝ} {g : ℝ → ℂ} {f p : ℝ → ℝ} {r M ε : ℝ}
    (s : ShiftTransform.Shift μ g r M) (hε : 0 ≤ ε)
    (hf : Integrable (fun t => Complex.ofReal (deriv f t)*g t) μ)
    (hp : Integrable (fun t => Complex.ofReal (deriv p t)*g t) μ)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, |deriv f t - deriv p t| ≤ ε * weight r t) :
    ‖coefficient μ g f - coefficient μ g p‖ ≤ ε*M := by
  rw [coefficient,coefficient,← integral_sub hf hp]
  refine (norm_integral_le_of_norm_le (s.weighted.const_mul ε) ?_).trans ?_
  · filter_upwards [s.supported] with t ht
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left s.mass hε

def massConstant (r : ℝ) := ∑' n, EndpointShells.major r 1 n

theorem massConstant_nonneg (r : ℝ) : 0 ≤ massConstant r := by
  apply tsum_nonneg
  intro n
  unfold EndpointShells.major
  positivity

theorem mass_scaling (r M : ℝ) : (∑' n, EndpointShells.major r M n) = M * massConstant r := by
  rw [massConstant,← tsum_mul_left]
  apply tsum_congr; intro n
  unfold EndpointShells.major
  ring

theorem rank_cost {α r ε M : ℝ} (hα : 0 < α) (hr : r ∈ Ioo (0:ℝ) 1) (hε : 0 ≤ ε)
    (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, |deriv (Renyi.entropy α) t - P.derivative.eval t| ≤ ε*weight r t)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : H →L[ℂ] H} {F G : (ℝ → ℝ) → ℝ}
    (hF : CutTrace.Represents A F) (hG : CutTrace.Represents B G) (hc : RankBound.Cost (A-B) (r/2) M) :
    |(F (Renyi.entropy α)-G (Renyi.entropy α)) - (F P.eval-G P.eval)| ≤ ε*(2*M*massConstant r) := by
  obtain ⟨s,u,hF⟩ := hF
  obtain ⟨t,v,hG⟩ := hG
  obtain ⟨ι,w,x,y,d,hw,hc⟩ := hc
  have hcost : |(1:ℝ)| * (2*∑' i, w i^(r/2)) ≤ 2*M := by
    rw [abs_one,one_mul]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  have htails := RankShift.tails s t 1 d (half_pos hr.1) (by linarith [hr.2]) hw hcost
  have hs := EndpointShift.weighted htails hr
  have hf := RankShift.entropy s t 1 u v hα
  have hp := RankShift.formula s t 1 u v (polynomial_test P hP)
    (polynomial_finite s.finite (RankShift.levels s u) P)
    (polynomial_finite t.finite (RankShift.levels t v) P)
  have hh := coefficient_comparison hs hε hf.1 hp.1 (fun t ht => by rw [P.deriv]; exact h t ht)
  rw [hf.2,hp.2,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    RankShift.difference,RankShift.difference,one_mul,one_mul,
    hF _ (CutTrace.entropy hα),hG _ (CutTrace.entropy hα),
    hF _ (polynomial_profile P hP),hG _ (polynomial_profile P hP),mass_scaling] at hh
  exact hh

end Lattice.ColdTransfer
