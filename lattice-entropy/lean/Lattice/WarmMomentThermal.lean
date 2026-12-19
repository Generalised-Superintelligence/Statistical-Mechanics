module

public import Lattice.WarmMoment

/-!
# Positive-temperature Fermi occupations

Smooth energy dispersion yields a finite Fourier displacement moment
and a uniform strict gap from the endpoints zero and one.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol
open Lattice.Symbol Lattice.Cooling
namespace Lattice.WarmMoment

variable {d : Type*} [Fintype d] {e : UnitAddTorus d → ℝ} {μ T : ℝ}

theorem measurable_of_smooth (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) : Measurable e := by
  have m : Measurable (Wrapped.lift (0 : d → ℝ)) :=
    measurable_subtype_coe.comp (measurableEquivPiIoc (0:d→ℝ)).measurable
  have eq : e = (e ∘ Angular.wrap) ∘ Wrapped.lift (0 : d → ℝ) := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    exact ((measurableEquivPiIoc (0 : d → ℝ)).symm_apply_apply t).symm
  rw [eq]
  exact he.continuous.measurable.comp m

theorem thermal_smooth (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (hp : 0 < T) :
    ContDiff ℝ ∞ (occupation e μ T ∘ Angular.wrap) := by
  have h : ContDiff ℝ ∞ (fun x => (e (Angular.wrap x)-μ)/T) :=
    (he.sub contDiff_const).div_const T
  have h₂ : ContDiff ℝ ∞ (fun x => 1 + Real.exp ((e (Angular.wrap x)-μ)/T)) :=
    contDiff_const.add (Real.contDiff_exp.comp h)
  unfold occupation
  rw [ite_eq_right (ne_of_gt hp)]
  exact contDiff_const.div h₂ (fun x => by positivity)

theorem thermal_summable (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (hp : 0 < T) :
    Summable (fun h : d → ℤ => (1+‖Atoms.vec h‖)*‖coeff (occupation e μ T) h‖) :=
  summable (Cooling.valid (measurable_of_smooth he) μ T) (thermal_smooth he hp)

omit [Fintype d] in
theorem thermal_interior (hp : 0 < T) (t : UnitAddTorus d) :
    0 < occupation e μ T t ∧ occupation e μ T t < 1 := by
  rw [occupation,ite_eq_right (ne_of_gt hp)]
  have h := Real.exp_pos ((e t-μ)/T)
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

/-- The centered occupation is bounded in modulus by a fixed constant
strictly less than one, uniformly over the whole period torus. -/
theorem thermal_gap (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (hp : 0 < T) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ t : UnitAddTorus d, |2*occupation e μ T t - 1| ≤ ρ := by
  let f := fun x : E d => |2*occupation e μ T (torus x) - 1|
  have c : Continuous f :=
    ((continuous_const.mul (lifted_smooth (thermal_smooth he hp)).continuous).sub
      continuous_const).abs
  obtain ⟨y,hy,_⟩ := representative (0 : UnitAddTorus d)
  obtain ⟨x,hx,hmax⟩ := (box_compact (d := d)).exists_isMaxOn ⟨y,hy⟩ c.continuousOn
  refine ⟨f x,abs_nonneg _,?_,fun t => ?_⟩
  · obtain ⟨p,q⟩ := thermal_interior (e := e) (μ := μ) hp (torus x)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · obtain ⟨z,hz,eq⟩ := representative t
    have h : f z ≤ f x := hmax hz
    simpa only [f,eq] using h

end Lattice.WarmMoment
