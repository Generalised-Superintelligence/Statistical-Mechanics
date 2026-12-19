module

public import Continuum.HalfOccupation
public import Continuum.Multipliers
public import Continuum.OffBandLog

/-!
# Unitary modulation by the logarithmic phase of a band
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace
open scoped Real
open Continuum.Band (Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalHalf (half)
open Continuum.OffBandLog (band ell divided)
namespace Continuum.HalfPhase

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

abbrev μ := volume.restrict (Γ).region
abbrev square := μ.prod μ

theorem region : (Γ).region = band := by
  change Metric.ball (0:ℝ) 1 = Ioo (-1) 1
  simp [Real.ball_eq_Ioo]

theorem finite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (Band.finite Γ).ne

/-- Bounded vectors form a core for testing matrix entries. -/
def Test (f : Dom Γ) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ p ∂μ, ‖f p‖ ≤ K

theorem simple (a : Lp.simpleFunc ℂ 2 μ) : Test a.val := by
  let s := Lp.simpleFunc.toSimpleFunc a
  obtain ⟨M,hM⟩ := (s.finite_range.image (fun z => ‖z‖)).bddAbove
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun a] with p h
  change s p = a.val p at h
  rw [← h]
  exact (hM ⟨s p,mem_range_self _,rfl⟩).trans (le_max_right _ _)

theorem estimate {T : Op} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f g : Dom Γ, Test f → Test g → ‖⟪f,T g⟫_ℂ‖ ≤ C * ‖f‖ * ‖g‖) :
    ‖T‖ ≤ C := by
  have d := Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) (p := 2) (by norm_num)
  have b (f g : Dom Γ) : ‖⟪f,T g⟫_ℂ‖ ≤ C * ‖f‖ * ‖g‖ := by
    refine d.induction_on (p := fun x => ‖⟪x,T g⟫_ℂ‖ ≤ C * ‖x‖ * ‖g‖) f
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro a
    refine d.induction_on (p := fun y => ‖⟪a.val,T y⟫_ℂ‖ ≤ C * ‖a.val‖ * ‖y‖) g
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    exact fun e => h _ _ (simple a) (simple e)
  refine opNorm_le_of_re_inner_le hC fun x y hx hy => (Complex.re_le_norm _).trans ?_
  rw [norm_inner_symm]
  simpa only [hx,hy,mul_one] using b y x

def twist (v p : ℝ) := Complex.exp (↑(v * (ell p / (2*π))) * Complex.I)

theorem measurable (v : ℝ) : Measurable (twist v) := by
  have h := OffBandLog.measurable_ell
  unfold twist
  fun_prop

theorem unit (v p : ℝ) : ‖twist v p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def U (v : ℝ) : Op := (Multipliers.exists_map μ (measurable v) (fun p => (unit v p).le)).choose

theorem acts (v : ℝ) : Multipliers.Acts (U v) (twist v) :=
  (Multipliers.exists_map μ (measurable v) (fun p => (unit v p).le)).choose_spec

theorem unitary (v : ℝ) : Mixer.UnitaryMap (U v) :=
  Multipliers.unitary (acts v) (measurable v) (unit v)

theorem stable {f : Dom Γ} (a : Test f) (v : ℝ) : Test (U v f) := by
  obtain ⟨K,c,b⟩ := a
  refine ⟨K,c,?_⟩
  filter_upwards [acts v f,b] with p j k
  rwa [j,norm_mul,unit,one_mul]

def flow (v : ℝ) : Op := adjoint (U v) * half * U v

theorem initial : flow 0 = half := by
  have h : twist 0 = 1 := by ext1 p; simp [twist]
  have i : U 0 = 1 := Multipliers.unique (acts 0) (by rw [h]; exact Multipliers.one)
  rw [flow,i,adjoint_one,one_mul,mul_one]

theorem bound (v : ℝ) : ‖flow v‖ ≤ 1 := by
  have b := Mixer.unit_norm (unitary v)
  have a : ‖adjoint (U v)‖ ≤ 1 := by simpa using b
  have c : ‖half‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact IntervalHalf.contract Γ f
  have m {x y : Op} (j : ‖x‖ ≤ 1) (k : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) j).trans k)
  exact m (m a c) b

theorem entry (v : ℝ) (f g : Dom Γ) :
    ⟪f,flow v g⟫_ℂ = ⟪U v f,half (U v g)⟫_ℂ := by
  change ⟪f,adjoint (U v) (half (U v g))⟫_ℂ = _
  rw [adjoint_inner_right]

theorem drift (v : ℝ) (f g : Dom Γ) :
    ⟪f,(flow v - flow v * flow v) g⟫_ℂ =
      ⟪U v f,(half - half * half) (U v g)⟫_ℂ := by
  rw [sub_apply,inner_sub_right,entry,sub_apply,inner_sub_right]
  change _ - ⟪f,flow v (adjoint (U v) (half (U v g)))⟫_ℂ = _
  rw [entry,(unitary v).2]
  rfl

end Continuum.HalfPhase
