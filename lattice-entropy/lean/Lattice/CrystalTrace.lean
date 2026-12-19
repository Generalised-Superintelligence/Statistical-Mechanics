module

public import Lattice.WarmOperatorSea
public import Lattice.WarmOperatorVariance
public import Lattice.LayerExit

/-!
# Reading both observables directly as operator traces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff InnerProductSpace lp Lattice.WarmSeriesLimit
open Lattice.Symbol (Occupation sea)
open Lattice.Cooling (valid occupation)
open Lattice.LevelChart (Coordinates lift)
open Lattice.WarmCut (Operator splitAt)
open Lattice.LatticeFourier (op)
open Lattice.LayerTransfer (variance)
open Continuum.TraceWeight (Represents)
open Continuum.Renyi (entropy)
namespace Lattice.CrystalTrace

variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ} {μ α T : ℝ}
  {Q : Finset (d → ℤ) → ℝ} {a : UnitAddTorus d → ℝ}

/-- Half the trace of the difference after deleting both off-diagonal
blocks. The representing functional tests all two-sided products. -/
def Symmetric (ha : Occupation a) (f : ℝ → ℝ) (Q : Finset (d → ℤ) → ℝ) :=
  ∀ E : Finset (d → ℤ), ∃ F : Operator (d → ℤ) →L[ℂ] ℂ,
    Represents (cfc f (splitAt E (op ha)) - cfc f (op ha)) F ∧
      F 1 = ((2 * Q E : ℝ) : ℂ)

theorem unique {ha : Occupation a} {f : ℝ → ℝ} {Q' : Finset (d → ℤ) → ℝ}
    (u : Symmetric ha f Q) (v : Symmetric ha f Q') : Q = Q' := by
  funext E
  obtain ⟨F,hF,e⟩ := u E
  obtain ⟨G,hG,t⟩ := v E
  rw [Continuum.TraceWeight.unique hF hG,t] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (Complex.ofReal_injective e.symm)

/-- Both choices in the definition of Q in the paper. -/
def Observable (ha : Occupation a) (f : ℝ → ℝ) (Q : Finset (d → ℤ) → ℝ) :=
  Q = SiteTrace.excess ha f ∨ Symmetric ha f Q

theorem filled_trace {S : Set (UnitAddTorus d)} (m : MeasurableSet S) (hα : 0 < α) :
    Symmetric (sea m) (entropy α) (OuterTrace.entropyM (sea m) hα) := by
  rw [OuterPurity.entropyM_eq m hα]
  exact fun E => WarmOperatorSea.entropy_relative m E hα

theorem entropy_trace (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (hT : 0 ≤ T) (hα : 0 < α) :
    Symmetric (valid mg μ T) (entropy α) (OuterTrace.entropyM (valid mg μ T) hα) := by
  rcases hT.eq_or_lt with rfl|t
  · have aux (b : UnitAddTorus d → ℝ) (hb : Occupation b)
        (w : b = Symbol.filled (Cooling.seaSet g μ)) :
        Symmetric hb (entropy α) (OuterTrace.entropyM hb hα) := by
      subst b
      exact filled_trace (Cooling.sea_meas mg μ) hα
    exact aux _ _ (by simp [occupation])
  exact fun E => WarmOperator.thermal_entropy hg t hα E

theorem entropy_iff {mg : Measurable g} (hg : ContDiff ℝ ∞ (lift g))
    (hT : 0 ≤ T) (hα : 0 < α) :
    Observable (valid mg μ T) (entropy α) Q ↔
      EntropySampling.Observable (valid mg μ T) hα Q := by
  have s := entropy_trace (μ := μ) mg hg hT hα
  exact or_congr Iff.rfl ⟨fun w => unique w s,fun e => e.symm ▸ s⟩

theorem number_trace (ha : Occupation a) : Symmetric ha variance (OuterVariance.qM ha) := by
  have e : OuterVariance.qM ha = Surface.excess a :=
    EdgeOscillation.eq (h := ha) (Or.inr rfl)
  rw [e]
  exact WarmOperatorVariance.variance_relative ha

theorem number_iff (ha : Occupation a) :
    Observable ha variance Q ↔ EdgeOscillation.Observable ha Q := by
  have s := number_trace ha
  exact or_congr Iff.rfl ⟨fun w => unique w s,fun e => e.symm ▸ s⟩

#print axioms entropy_iff
#print axioms number_iff

end Lattice.CrystalTrace
