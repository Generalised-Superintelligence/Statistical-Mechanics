module

public import Continuum.ExponentialWeights
public import Continuum.FiniteSelectors

/-!
# A finite library of unitary phases with a common cost bound
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.Band (Window Dom)
open Continuum.Multipliers (Acts)
open Continuum.BoundaryControl (Controls)
open scoped Classical
open Continuum.SwitchFunctions (Good)
open Continuum.ExponentialWeights (coefficient)
namespace Continuum.SwitchPhase

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E} {q : ℝ} {f g : E → ℝ}
variable {δ : ℝ}

def angle : ℂ := Real.pi * Complex.I

def phase (g : E → ℝ) (x : E) := Complex.exp (angle * (g x:ℂ))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable (h : Measurable f) : Measurable (phase f) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem unit (f : E → ℝ) (x : E) : ‖phase f x‖ = 1 := by
  unfold phase angle
  rw [mul_right_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

theorem cost (p : 0 < q) (r : q < 1) (h : Good D q f) :
    ∃ (C : ℝ) (T : Dom D →L[ℂ] Dom D), 0 ≤ C ∧ Acts T (phase f) ∧ Controls T q C := by
  obtain ⟨A,V,e,b,v⟩ := h.operator
  obtain ⟨T,j⟩ := Multipliers.exists_map (volume.restrict D.region)
    (measurable h.measurable) (fun x => (unit f x).le)
  let w (n : ℕ) (x : E) := (f x:ℂ)^n
  have s : HasSum (fun n => coefficient angle n • (V^n)) T := by
    apply MultiplierSeries.sum (w := w) (fun i => Multipliers.power b i) j
      (ExponentialWeights.absolute angle)
    · intro i x
      unfold w
      rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (h.range x).1]
      exact pow_le_one₀ (h.range x).1 (h.range x).2
    exact ae_of_all _ fun x => ExponentialWeights.sum angle (f x)
  have k := BoundaryControl.series p r.le s
    (fun n => BoundaryControl.power v (SwitchFunctions.norm h b) n)
    (ExponentialWeights.weighted angle p A)
  exact ⟨_,T,tsum_nonneg (fun i => by positivity),j,k⟩

theorem common (D : Window E) (p : 0 < q) (r : q < 1) (d : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ⊆ D.region, ∀ Y ⊆ D.region,
      (∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) →
      ∃ (u : E → ℂ) (T : Dom D →L[ℂ] Dom D), Acts T u ∧ Measurable u ∧
        (∀ x, ‖u x‖ = 1) ∧ (∀ x ∈ X, u x = 1) ∧ (∀ y ∈ Y, u y = -1) ∧ Controls T q C := by
  obtain ⟨s,g,h⟩ := FiniteSelectors.library D p r d
  have k (j : s) := cost p r (g j j.2)
  choose c T v b l using k
  refine ⟨∑ j, c j,Finset.sum_nonneg (fun i _ => v i),?_⟩
  intro X x Y y e
  obtain ⟨f,m,a,u⟩ := h Y y X x (fun j n i w => by rw [dist_comm]; exact e _ w _ n)
  let i : s := ⟨f,m⟩
  refine ⟨phase f,T i,b i,measurable (g f m).measurable,unit f,?_,?_,?_⟩
  · intro z t
    simp [phase,u z t]
  · intro z t
    simp [phase,a z t,angle,Complex.exp_pi_mul_I]
  exact BoundaryControl.mono (l i) (Finset.single_le_sum (fun j _ => v j) (Finset.mem_univ i))

end Continuum.SwitchPhase
