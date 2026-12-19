module

public import Continuum.Multipliers

/-!
# Restriction, its adjoint and the indicator projection
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open scoped ENNReal
open Continuum.Mixer (UnitaryMap)
open Continuum.Multipliers (Acts)
namespace Continuum.ZeroExtension

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}

abbrev Full (μ : Measure Ω) := Lp ℂ 2 μ
abbrev Cut (μ : Measure Ω) (s : Set Ω) := Lp ℂ 2 (μ.restrict s)

theorem restrict_mem (s : Set Ω) (f : Full μ) :
    MemLp f 2 (μ.restrict s) :=
  (Lp.memLp f).mono_measure Measure.restrict_le_self

def restrictLinear (μ : Measure Ω) (s : Set Ω) : Full μ →ₗ[ℂ] Cut μ s where
  toFun x := (restrict_mem s x).toLp _
  map_add' x y := by
    apply Lp.ext
    refine ((restrict_mem s (x+y)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
    filter_upwards [(restrict_mem s x).coeFn_toLp,(restrict_mem s y).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_add x y)] with p a b c
    simp only [Pi.add_apply,a,b,c]
  map_smul' z x := by
    change _ = z • (restrict_mem s x).toLp _
    apply Lp.ext
    refine ((restrict_mem s (z • x)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
    filter_upwards [(restrict_mem s x).coeFn_toLp,ae_restrict_of_ae (Lp.coeFn_smul z x)] with p a b
    simp only [Pi.smul_apply,a,b]

theorem restrict_bound (μ : Measure Ω) (s : Set Ω) (f : Full μ) :
    ‖restrictLinear μ s f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul,Lp.norm_def,Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
  exact (eLpNorm_congr_ae (restrict_mem s f).coeFn_toLp).le.trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

def restrict (μ : Measure Ω) (s : Set Ω) : Full μ →L[ℂ] Cut μ s :=
  (restrictLinear μ s).mkContinuous 1 (restrict_bound μ s)

theorem action (s : Set Ω) (x : Full μ) : restrict μ s x =ᵐ[μ.restrict s] x :=
  (restrict_mem s x).coeFn_toLp

def pad (μ : Measure Ω) (s : Set Ω) : Cut μ s →L[ℂ] Full μ := adjoint (restrict μ s)

theorem extension (m : MeasurableSet s) (y : Cut μ s) :
    pad μ s y =ᵐ[μ] s.indicator (y : Ω → ℂ) := by
  have a : MemLp (s.indicator (y : Ω → ℂ)) 2 μ :=
    (memLp_indicator_iff_restrict m.nullMeasurableSet).mpr (Lp.memLp y)
  suffices e : pad μ s y = a.toLp _ by rw [e]; exact a.coeFn_toLp
  apply ext_inner_left ℂ
  intro x
  rw [pad,adjoint_inner_right,L2.inner_def,L2.inner_def]
  refine (integral_congr_ae (show _ =ᵐ[μ.restrict s] fun p => ⟪x p,y p⟫_ℂ from
    (action s x).mono fun p h => by rw [h])).trans ?_
  rw [← integral_indicator m]
  apply integral_congr_ae
  filter_upwards [a.coeFn_toLp] with p h
  rw [h]
  by_cases b : p ∈ s
  · rw [indicator_of_mem b,indicator_of_mem b]
  rw [indicator_of_notMem b,indicator_of_notMem b,inner_zero_right]

theorem cancel (m : MeasurableSet s) (x : Cut μ s) : restrict μ s (pad μ s x) = x := by
  apply Lp.ext
  refine (action s _).trans ?_
  filter_upwards [ae_restrict_of_ae (extension m x),ae_restrict_mem m] with p v l
  rw [v,indicator_of_mem l]

theorem inner (m : MeasurableSet s) (x y : Cut μ s) : ⟪pad μ s x,pad μ s y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [show pad μ s y = adjoint (restrict μ s) y from rfl,adjoint_inner_right,cancel m]

def mark (s : Set Ω) : Ω → ℂ := s.indicator (fun _ => 1)

theorem mask (μ : Measure Ω) (m : MeasurableSet s) :
    Acts (pad μ s ∘L adjoint (pad μ s)) (mark s) := by
  intro x
  rw [comp_apply,show adjoint (pad μ s) = restrict μ s from adjoint_adjoint _]
  refine (extension m _).trans (((ae_eq_restrict_iff_indicator_ae_eq m).mp (action s x)).trans ?_)
  exact ae_of_all _ fun p => by by_cases h : p ∈ s <;> simp [mark,h]

end Continuum.ZeroExtension
