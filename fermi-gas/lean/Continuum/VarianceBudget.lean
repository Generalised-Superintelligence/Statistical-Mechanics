module

public import Continuum.MixedReduction

/-!
# Number variance controlled by a rank-one expansion
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.VarianceResolvent (variance)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.PhaseSwitch (Marker)
open Continuum.OrthogonalJoin (embed)
open Continuum.PhaseDefect (comm)
namespace Continuum.VarianceBudget

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {q M c : ℝ}

theorem estimate {μ : Measure ℝ} {g : ℝ → ℂ} (p : EndpointShift.Tails μ g q M) :
    ‖ShiftIntegral.coefficient μ g variance‖ ≤ M := by
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (LogResolvent.mass p))
  refine integral_mono_ae (VarianceResolvent.finite p).norm p.integrable.norm ?_
  filter_upwards [p.supported] with x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,VarianceResolvent.derivative]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem difference {F G : Functional} (x : Represents A F) (y : Represents B G)
    (a : 0 < q) (b : q ≤ 1) (p : Cost (A-B) q M) (c : ℝ) :
    |c*(F-G) variance| ≤ |c| * (2*M) := by
  obtain ⟨s,u,l⟩ := x
  obtain ⟨t,v,m⟩ := y
  obtain ⟨ι,w,f,g,d,k,o⟩ := p
  have e := RankShift.tails s t c d a b k
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left o (by norm_num : (0:ℝ) ≤ 2))
      (abs_nonneg c))
  have r := estimate e
  have z := (RankShift.formula s t c u v TraceTests.variance
    (VarianceResolvent.finite (TraceTests.ordinary s.finite (RankShift.levels s u)))
    (VarianceResolvent.finite (TraceTests.ordinary t.finite (RankShift.levels t v)))).2
  rw [z,Complex.norm_real,Real.norm_eq_abs,RankShift.difference,
    l _ CutTrace.fluctuation,m _ CutTrace.fluctuation] at r
  exact r

theorem bound {U P X Y Z : H →L[ℂ] H} {F G J L : Functional}
    (d : Marker U X Y Z) (x : ‖X+Z‖ ≤ 1) (y : ‖Y+Z‖ ≤ 1)
    (f : Represents (embed (X+Y+Z) P) F) (g : Represents (embed Z P) G)
    (j : Represents (embed (X+Z) P) J) (l : Represents (embed (Y+Z) P) L)
    (a : 0 < q) (b : q ≤ 1) (p : Cost (comm U P) q M) (c : ℝ) :
    |c*((F+G)-(J+L)) variance| ≤ |c| * (2*(2^q*M)) :=
  difference (CutTrace.unitary (Mixer.unit d.unit) (CutTrace.join f g)) (CutTrace.join j l)
    a b (PhaseSwitch.bound d P x y p) c

end Continuum.VarianceBudget
