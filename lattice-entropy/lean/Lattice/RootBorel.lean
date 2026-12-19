module

public import Lattice.RootCompact
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Localizing a cancellation identity with Borel weights
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
namespace Lattice.RootBorel

variable {X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {p : Z → X} {g : Z → ℝ}

def Vanishes (μ : Measure Z) (p : Z → X) (g : Z → ℝ) :=
  ∀ f : X → ℝ, Continuous f → (∀ x, f x ∈ Icc (0:ℝ) 1) → ∫ z, f (p z) * g z ∂μ = 0

theorem closed (mp : Measurable p) (hg : Integrable g μ) (h : Vanishes μ p g)
    (s : Set X) (hs : IsClosed s) : ∫ z in p ⁻¹' s, g z ∂μ = 0 := by
  let δ (n : ℕ) := (1:ℝ) / (n+1)
  have pos (n) : 0 < δ n := by unfold δ; positivity
  let f (n : ℕ) (x : X) := (thickenedIndicator (pos n) s x : ℝ)
  have c (n) : Continuous (f n) := NNReal.continuous_coe.comp
    (thickenedIndicator (pos n) s).continuous
  have b (n x) : f n x ∈ Icc (0:ℝ) 1 :=
    ⟨NNReal.coe_nonneg _,by exact_mod_cast thickenedIndicator_le_one (pos n) s x⟩
  have lim : Tendsto (fun n => ∫ z, f n (p z) * g z ∂μ) atTop
      (𝓝 (∫ z, (p ⁻¹' s).indicator g z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
      (fun n => ((c n).measurable.comp mp).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) hg.norm ?_ ?_
    · intro n
      filter_upwards with z
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (b n (p z)).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (b n _).2
    · filter_upwards with z
      have l := (tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure
        pos tendsto_one_div_add_atTop_nhds_zero_nat s) (p z))
      rw [hs.closure_eq] at l
      have a := ((NNReal.continuous_coe.tendsto _).comp l).mul
        (tendsto_const_nhds (x := g z))
      by_cases u : p z ∈ s <;> simpa [f,Function.comp_def,indicator,u] using a
  simp_rw [fun n => h _ (c n) (b n),integral_indicator (mp hs.measurableSet)] at lim
  exact (tendsto_nhds_unique lim tendsto_const_nhds)

theorem restrict (mp : Measurable p) (hg : Integrable g μ) (h : Vanishes μ p g)
    (s : Set X) (hs : MeasurableSet s) : ∫ z in p ⁻¹' s, g z ∂μ = 0 := by
  have all : ∫ z, g z ∂μ = 0 := by
    simpa using h (fun _ => 1) continuous_const (by simp)
  have comp (t : Set X) (ht : MeasurableSet t)
      (e : ∫ z in p ⁻¹' t, g z ∂μ = 0) : ∫ z in p ⁻¹' tᶜ, g z ∂μ = 0 := by
    simpa [e,all] using integral_add_compl (mp ht) hg
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    simpa using comp _ hU.measurableSet.compl (closed mp hg h _ hU.isClosed_compl)
  | compl t ht u => exact comp t ht u
  | iUnion f d m a =>
    rw [preimage_iUnion,integral_iUnion (fun i => mp (m i))
      (fun i j ne => (d ne).preimage p) hg.integrableOn]
    simp [a]

#print axioms restrict

theorem pieces {ι : Type*} [Fintype ι] (mp : Measurable p)
    (j : X → ι) (mj : ∀ i, MeasurableSet {x | j x = i})
    (f : ι → Z → ℝ) (a : ∀ i, Integrable (f i) μ)
    (v : ∀ i, Vanishes μ p (f i)) :
    Integrable (fun z => f (j (p z)) z) μ ∧ (∫ z, f (j (p z)) z ∂μ) = 0 := by
  let s (i) := {x | j x = i}
  let b (i) := (p ⁻¹' s i).indicator (f i)
  have eq : (fun z => f (j (p z)) z) = (fun z => ∑ i, b i z) := by
    ext z
    simp [b,s,indicator]
  have i (k) (_ : k ∈ Finset.univ) : Integrable (b k) μ :=
    (a k).indicator (mp (mj k))
  rw [eq,integral_finsetSum Finset.univ i]
  refine ⟨integrable_finsetSum _ i,Finset.sum_eq_zero ?_⟩
  intro k _
  rw [show b k = (p ⁻¹' s k).indicator (f k) from rfl,
    integral_indicator (mp (mj k))]
  exact restrict mp (a k) (v k) _ (mj k)

theorem tiny {x C : ℝ} (h : ∀ ε : ℝ, 0 < ε → |x| ≤ C * ε) : x = 0 := by
  have a : |x| ≤ C * 0 :=
    ge_of_tendsto ((tendsto_const_nhds (x := C)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] 0) (𝓝 (0:ℝ))))
      ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).mono (fun ε hε => h ε hε))
  simpa using a

end Lattice.RootBorel
