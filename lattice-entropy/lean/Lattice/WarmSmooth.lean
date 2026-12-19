module

public import Lattice.WarmMomentThermal
public import Lattice.WarmBoundary

/-!
# Smooth periodic symbols satisfy the positive-temperature hypotheses
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol
open Lattice.Symbol Lattice.Cooling
namespace Lattice.WarmSmooth

variable {d : Type*} [Fintype d] {a e : UnitAddTorus d → ℝ} {μ T : ℝ}

/-- The continuous Euclidean lift descends through the compact period
cube, so smooth periodicity gives continuity on the torus itself. -/
theorem continuous (h : ContDiff ℝ ∞ (a ∘ Angular.wrap)) : Continuous a := by
  let Q : Set (WarmMoment.E d) := WarmMoment.box
  have hc : Continuous (a ∘ WarmMoment.torus) := (WarmMoment.lifted_smooth h).continuous
  have wt : Continuous (WarmMoment.torus (d := d)) := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' (1:ℝ)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : d => ℝ)))
  rw [continuous_iff_isClosed]
  intro C hC
  have eq : a ⁻¹' C = WarmMoment.torus '' (Q ∩ (a ∘ WarmMoment.torus) ⁻¹' C) := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,he⟩ := WarmMoment.representative t
      exact ⟨x,⟨hx, show a (WarmMoment.torus x) ∈ C by rw [he]; exact ht⟩,he⟩
    · rintro ⟨x,⟨_,hx⟩,rfl⟩
      exact hx
  rw [eq]
  exact ((WarmMoment.box_compact.inter_right (hC.preimage hc)).image wt).isClosed

/-- Every nonnegative integer power inherits the first displacement
moment of its Fourier coefficients by smoothness. -/
theorem powers (ha : Occupation a) (h : ContDiff ℝ ∞ (a ∘ Angular.wrap)) :
    WarmBoundary.PowerMoments a := by
  intro k
  have hp : Occupation (fun t => a t ^ k) := by
    refine ⟨ha.meas.pow_const k, fun t => ?_⟩
    exact ⟨pow_nonneg (ha.bounds t).1 _,pow_le_one₀ (ha.bounds t).1 (ha.bounds t).2⟩
  exact WarmMoment.summable hp (h.pow k)

/-- A smooth dispersion at strict positive temperature meets the
continuity, power-moment and uniform interior hypotheses. -/
theorem thermal_data (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (hp : 0 < T) :
    Continuous (occupation e μ T) ∧ WarmBoundary.PowerMoments (occupation e μ T) ∧
      ∃ u v : ℝ, 0 < u ∧ v < 1 ∧ ∀ t, occupation e μ T t ∈ Icc u v := by
  have h := WarmMoment.thermal_smooth (μ := μ) he hp
  have ha := Cooling.valid (WarmMoment.measurable_of_smooth he) μ T
  refine ⟨continuous h,powers ha h,?_⟩
  obtain ⟨ρ,_,hρ,b⟩ := WarmMoment.thermal_gap (μ := μ) he hp
  refine ⟨(1-ρ)/2,(1+ρ)/2,by linarith,by linarith,fun t => ?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp (b t)
  exact ⟨by linarith,by linarith⟩

end Lattice.WarmSmooth
