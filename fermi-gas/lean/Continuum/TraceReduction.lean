module

public import Continuum.ReferenceShift

/-!
# A scalar calibration criterion for entropy and number variance
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
open Continuum.LevelCount (mark count)
open Continuum.SpectrumCount (domain density Light)
open Continuum.SpectrumTrace (Test)
open Continuum.PositiveTrace (Spectrum)
open Continuum.RankExpansion (Resolves)
open ContinuousLinearMap InnerProductSpace
open Continuum.LogAllowance (estimate)
open Continuum.RankShift (signal difference)
open Continuum.ReferenceShift (residual)
open Continuum.VarianceResolvent (variance)
namespace Continuum.TraceReduction

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B : H →L[ℂ] H} (s : Spectrum A) (t : Spectrum B)
variable (a c : ℝ) (u : RankShift.Admissible s) (v : RankShift.Admissible t)
include u v

theorem entropy {α : ℝ} (p : 0 < α) :
    ‖coefficient domain (residual (signal s t c) a) (Renyi.entropy α)‖ =
      |difference s t c (Renyi.entropy α) - a * (Real.pi^2/6*(1+α⁻¹))| :=
  ReferenceShift.value (RankShift.entropy s t c u v p).1 (RankShift.entropy s t c u v p).2
    (LogShift.entropy p) (LogisticCoordinate.entropy p) a

theorem fluctuation :
    ‖coefficient domain (residual (signal s t c) a) variance‖ =
      |difference s t c variance - a| := by
  have z := RankShift.formula s t c u v TraceTests.variance
    (VarianceResolvent.finite (RankShift.ordinary s u))
    (VarianceResolvent.finite (RankShift.ordinary t v))
  simpa only [mul_one] using ReferenceShift.value z.1 z.2
    (VarianceResolvent.finite (LogShift.tails zero_lt_one))
    (ReferenceValue.variance.trans Complex.ofReal_one.symm) a

theorem resolvent {z : ℝ} (p : -1 < z) :
    ‖coefficient domain (residual (signal s t c) a) (test z)‖ =
      |difference s t c (test z) - a * (Real.log (1+z)/(1+z))| :=
  ReferenceShift.value (RankShift.resolvent s t c u v p).1 (RankShift.resolvent s t c u v p).2
    (LogResolvent.test_finite (LogShift.tails zero_lt_one) p) (ReferenceValue.resolvent p) a

theorem logarithm {z : ℝ} (p : -1 < z) :
    ‖coefficient domain (residual (signal s t c) a) (ell z)‖ =
      |difference s t c (ell z) - a * ((Real.log (1+z))^2/2)| :=
  ReferenceShift.value (RankShift.logarithm s t c u v p).1 (RankShift.logarithm s t c u v p).2
    (LogResolvent.log_finite (LogShift.tails zero_lt_one) p) (ReferenceValue.logarithm p) a

omit u v

/-- A bound on either family of real tests gives both traces. The target
amplitude a may depend on the operators and on the scale. -/
theorem reduction {α : ℝ} (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ (k m A₀ M : ℝ), 0 < k → 0 ≤ m → 0 ≤ A₀ → 0 ≤ M →
    ∃ η K V : ℝ, 0 < η ∧ 0 ≤ K ∧ 0 ≤ V ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {L N : E →L[ℂ] E} (s : Spectrum L) (t : Spectrum N) {ι : Type v}
        {w : ι → ℝ} {x y : ι → E} {a c r : ℝ}, 1 ≤ r →
        RankShift.Admissible s → RankShift.Admissible t → Resolves (L-N) w x y →
        (Summable fun i => w i^q) →
        |c| * (2*∑' i, w i^q) + |a| * (2+q⁻¹) ≤ M*Real.log (2+r) →
        ((∀ z : ℝ, -1 < z → |difference s t c (test z) - a * (Real.log (1+z)/(1+z))| ≤
            A₀*r^(-k)*price z^m) ∨
         (∀ z : ℝ, -1 < z → |difference s t c (ell z) - a * ((Real.log (1+z))^2/2)| ≤
            A₀*r^(-k)*price z^m)) →
        |difference s t c (Renyi.entropy α) - a * (Real.pi^2/6*(1+α⁻¹))| ≤ K*r^(-η) ∧
        |difference s t c variance - a| ≤ V*r^(-(k/8)) := by
  obtain ⟨q,h,d⟩ := LogAllowance.reduction p
  refine ⟨q,h,?_⟩
  intro k m A₀ M j l e g
  obtain ⟨η,K,r',v',z⟩ := d k m A₀ M j l e g
  obtain ⟨V,v₀,d'⟩ := VarianceResolvent.reduction j l e g
  refine ⟨η,K,V,r',v',v₀,?_⟩
  intro E _ _ _ L N s t ι w x y a c r t₀ u v w' n f o
  have y' := ReferenceShift.tails (RankShift.tails s t c w' h.1 h.2.le n le_rfl) h.1 f
  have est : estimate domain (residual (signal s t c) a) test k m A₀ r ∨
      estimate domain (residual (signal s t c) a) ell k m A₀ r := by
    rcases o with o|o
    · left
      intro r h
      rw [resolvent s t a c u v h]
      exact o _ h
    right
    intro r h
    rw [logarithm s t a c u v h]
    exact o _ h
  rw [← entropy s t a c u v p,← fluctuation s t a c u v]
  exact ⟨(z t₀ y' est).2,d' t₀ y' est⟩

end Continuum.TraceReduction
