module

public import Dipolar.Board

/-!
# The stationary minimum through the accumulation exchange

The minimizing measures are supported on the displayed checkerboards
and their translates, with both orientations allowed. Every width in
a tie gives its own attaining measure. At the accumulation exchange
the only minimizing patterns are the two stripe orientations of width
one and their translates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Function Set
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.PlaneEnergy Dipolar.LineGain
open Dipolar.CheckerLaw Dipolar.CheckerBound Dipolar.Board Dipolar.AxialSum

namespace Dipolar.CheckerMinimum

variable {k : ℕ} (p : 0 < k)

def orbitLaw (v : Bool) (d : ℤ) := (UniformRun.law k).map (sample p v d)

theorem probability (v : Bool) (d : ℤ) : IsProbabilityMeasure (orbitLaw p v d) := by
  let _ := UniformRun.probability p
  exact ⟨by rw [orbitLaw,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem permutes (R : Equiv.Perm (Phase k)) : MeasurePreserving R (UniformRun.law k)
    (UniformRun.law k) := by
  apply MeasurePreserving.smul_measure
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun z => ?_⟩
  have e : R ⁻¹' {z} = {R.symm z} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff]
    exact R.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),e,
    Measure.count_singleton,Measure.count_singleton]

theorem stationary (v : Bool) (d : ℤ) : Invariant (orbitLaw p v d) := by
  intro a
  let R := rotate p ^ offset v k d a
  have e : (shift a) ∘ (sample p v d) = sample p v d ∘ R :=
    funext (Board.translate p v d a)
  refine ⟨(shift a).measurable,?_⟩
  unfold orbitLaw
  rw [Measure.map_map (shift a).measurable (measurable_of_countable _),e,
    ← Measure.map_map (measurable_of_countable _) (permutes R).measurable,
    (permutes R).map_eq]

theorem support (v : Bool) (d : ℤ) :
    ∀ᵐ x ∂orbitLaw p v d, ∃ y, sample p v d y = x := by
  have e := (Set.finite_range (sample p v d)).measurableSet
  exact (ae_map_iff (measurable_of_countable _).aemeasurable e).mpr
    (Eventually.of_forall fun y => mem_range_self y)

variable {μ : Measure Config} {J B : ℝ} {h : ℕ}

theorem uniform (inv : Invariant μ) (a : Site) (x : Config) :
    μ {shift a x} = μ {x} := by
  have e : (shift a) ⁻¹' {shift a x} = {x} := by
    ext z; simp
  exact ((inv a).measure_preimage (measurableSet_singleton (shift a x)).nullMeasurableSet).symm.trans
    (congrArg μ e)

theorem tied (w : choice J h) (hp : 0 < h) (t : LinePhase.tie true J h k) (v : Bool) (B : ℝ) :
    energy (orbitLaw p v 1) J B = reference J h := by
  let _ := probability p v 1
  apply sufficient (stationary p v 1) w _ B
  filter_upwards [support p v 1] with x hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨v,patterned p v 1 y,Or.inr ⟨hp,k,p,y,t,Board.orbit p v y⟩⟩

theorem limiting (high : Moments.threshold ≤ J) (v : Bool) (B : ℝ) :
    energy (orbitLaw (show 0 < 1 by decide) v 0) J B = reference J 0 := by
  let q : 0 < (1:ℕ) := by decide
  let _ := probability q v 0
  apply sufficient (stationary q v 0) (Or.inl ⟨rfl,high⟩) _ B
  filter_upwards [support q v 0] with x hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨v,patterned q v 0 y,Or.inl ⟨rfl,constant q v y⟩⟩

theorem attained (w : choice J h) (B : ℝ) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧ energy μ J B = reference J h := by
  rcases w with ⟨rfl,high⟩|b
  · let q : 0 < (1:ℕ) := by decide
    exact ⟨_,probability q false 0,stationary q false 0,limiting high false B⟩
  · exact ⟨_,probability b.1 false 1,stationary b.1 false 1,
      tied b.1 (Or.inr b) b.1 (Or.inl rfl) false B⟩

/-- The uniform field interval comes from the elementary analytic bounds.
No finite sample of Fourier frequencies is used. -/
theorem stationary_minimum (low : J ≤ Moments.threshold) (field : |B| ≤ 101/11520) :
    ∃ h, choice J h ∧
      (∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧ energy μ J B = reference J h) ∧
      ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
        reference J h ≤ energy μ J B ∧
        (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x) := by
  obtain ⟨h,w⟩ := exists_choice J
  exact ⟨h,w,attained w B,fun _ _ inv => classification inv w (margin_pos low field h)⟩

end Dipolar.CheckerMinimum
