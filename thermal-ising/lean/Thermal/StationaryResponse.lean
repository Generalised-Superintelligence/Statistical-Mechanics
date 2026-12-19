module

public import Thermal.TwoSignals
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The closed graph of the exchange response

The exchange and the law may vary together. If responses on opposite
sides of a target are attained at two exchanges, compactness and
connectedness give an exchange attaining the target or straddling it.
No differentiability or uniqueness is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Thermal.Specification Thermal.SquareSignal
open Thermal.Pure Thermal.PeriodicDefects Thermal.TiltedDensity Thermal.TranslationAverage
open Thermal.WeakLimit

namespace Thermal.StationaryResponse

def At (β J : ℝ) (μ : Law Plane) := IsGibbs (dipolar J) β μ ∧ Invariant μ

variable {μ : Law Plane} {J K β : ℝ}

theorem exists_at (β J : ℝ) : ∃ μ, At β J μ := InvariantLaw.physical J β

theorem fixed_of_invariant (inv : Invariant μ) (a : Plane) : fixed a μ := by
  intro f hf
  have h := integral_map (μ := (μ : Measure State)) (inv a).measurable.aemeasurable hf.aestronglyMeasurable
  rw [(inv a).map_eq] at h
  exact h.symm

theorem balance (law : IsGibbs (dipolar J) β μ) (i : Plane) :
    balanced (dipolar J) β i μ := by
  intro f hf
  let l := fun x => f (Specification.flip i x)
  let r := fun x => Real.exp (2 * β * row (dipolar J) i x) * f x
  have cl : Continuous l := hf.comp (continuous_flip i)
  have cr : Continuous r :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_row (dipolar J) i))).mul hf
  change (∫ x, l x ∂(μ : Measure State)) = ∫ x, r x ∂(μ : Measure State)
  rw [law {i} _ cl,law {i} _ cr]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have a := finite_balanced (dipolar J) β x (A := {i}) (i := i) (by simp) f hf
  rw [mean_finiteLaw,mean_finiteLaw] at a
  exact a

theorem limit {t : ℕ → ℝ} {ν : ℕ → Law Plane} (a : Tendsto t atTop (𝓝 J))
    (b : Tendsto ν atTop (𝓝 μ)) (h : ∀ n, At β (t n) (ν n)) : At β J μ := by
  constructor
  · exact gibbs_limit (P := dipolar) (inversePower_affine (s := 3)
      (by norm_num : ((2:ℕ):ℝ)<3)) b a (fun i => Eventually.of_forall fun n => balance (h n).1 i)
  · intro i
    apply preserving (a := i)
    exact (TranslationAverage.closed i).mem_of_tendsto b (Eventually.of_forall fun n =>
      fixed_of_invariant (h n).2 i)

theorem cont : Continuous response := continuous_mean (TiltedBudget.continuous_signal 0)

def meets (β : ℝ) (s : Set ℝ) := {J | ∃ μ, At β J μ ∧ response μ ∈ s}

theorem closed (β : ℝ) (s : Set ℝ) (c : IsClosed s) : IsClosed (meets β s) := by
  apply IsSeqClosed.isClosed
  intro t J a r
  choose ν b w using (show ∀ i, ∃ μ, At β (t i) μ ∧ response μ ∈ s from a)
  obtain ⟨μ,φ,k,u⟩ := CompactSpace.tendsto_subseq ν
  exact ⟨μ,limit (r.comp k.tendsto_atTop) u (fun n => b (φ n)),
    c.mem_of_tendsto ((cont.tendsto μ).comp u) (Eventually.of_forall fun n => w (φ n))⟩

theorem bracket {v : ℝ} (o : J ≤ K)
    (a : ∀ μ, At β J μ → response μ ≤ v) (b : ∀ μ, At β K μ → v ≤ response μ) :
    ∃ R ∈ Icc J K, (∃ μ, At β R μ ∧ response μ ≤ v) ∧
      ∃ ν, At β R ν ∧ v ≤ response ν := by
  obtain ⟨μ,h⟩ := exists_at β J
  obtain ⟨ν,k⟩ := exists_at β K
  have d : Icc J K ⊆ meets β (Iic v) ∪ meets β (Ici v) := by
    intro R _
    obtain ⟨ρ,w⟩ := exists_at β R
    exact (le_total (response ρ) v).imp (fun z => ⟨ρ,w,z⟩) (fun z => ⟨ρ,w,z⟩)
  obtain ⟨R,g,z⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (closed β _ isClosed_Iic) (closed β _ isClosed_Ici) d
    ⟨J,left_mem_Icc.mpr o,μ,h,a μ h⟩ ⟨K,right_mem_Icc.mpr o,ν,k,b ν k⟩
  exact ⟨R,g,z⟩

end Thermal.StationaryResponse
