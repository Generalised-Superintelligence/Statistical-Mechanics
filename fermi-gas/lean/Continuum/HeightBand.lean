module

public import Continuum.HeightIntegral

/-!
# Uniform volume of a thin graph neighbourhood
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.HeightIntegral (fibres strip)
namespace Continuum.HeightBand

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


variable (G : Graph E) {R t : ℝ}

def layer (G : Graph E) (R t : ℝ) :=
  closedBall (0:E) R ∩ {x | |G.g x| ≤ t}

omit [FiniteDimensional ℝ E] in
theorem measurable (R t : ℝ) : MeasurableSet (layer G R t) :=
  measurableSet_closedBall.inter (measurableSet_le G.continuous.abs.measurable measurable_const)

theorem finite (R t : ℝ) : volume (layer G R t) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne

theorem small (q : 0 ≤ t) (k : t ≤ 1) (R : ℝ) :
    volume.real (layer G R t) ≤ volume.real (closedBall (0:E) (R+2)) * (2*t) := by
  let F := (layer G R t).indicator (fun _ => (1:ℝ))
  let V := closedBall (0:E) (R+2)
  have m := measurable G R t
  have d : Integrable F := (integrable_indicator_iff m).mpr (integrableOn_const (finite G _ _))
  obtain ⟨i,j⟩ := HeightIntegral.along G (measurable_const.indicator m) d
  have w : ∫ x, F x = volume.real (layer G R t) := integral_indicator_one m
  have a : Integrable (V.indicator (fun _ => 2*t)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  rw [← w,← j,← smul_eq_mul,← integral_indicator_const (2*t) (show MeasurableSet V from
    measurableSet_closedBall)]
  apply integral_mono i a
  intro y
  by_cases b : y ∈ strip G
  · rw [fibres,indicator_of_mem b]
    have u : |G.g y| ≤ 1 := by
      change G.g y ∈ Icc 0 1 at b
      rw [abs_of_nonneg b.1]
      exact b.2
    let T := {s : ℝ | foot G y + s • G.e ∈ layer G R t}
    have o : MeasurableSet T := m.preimage (show Measurable (fun s : ℝ => foot G y+s • G.e)
      by fun_prop)
    have l : (fun s : ℝ => F (foot G y+s • G.e)) = T.indicator 1 := by
      funext s
      simp [T,F,indicator]
    have r : T ⊆ Icc (-t) t := by
      intro s h
      have e : |G.g (foot G y+s • G.e)| ≤ t := h.2
      rw [G.height,GraphWindow.level,zero_add] at e
      exact abs_le.mp e
    rw [l,integral_indicator_one o]
    by_cases f : y ∈ V
    · rw [indicator_of_mem f]
      exact (measureReal_mono r (by simp)).trans_eq
        ((Real.volume_real_Icc_of_le (by linarith)).trans (by ring))
    rw [indicator_of_notMem f]
    have v : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s p
      apply f
      have e := mem_closedBall.mp (show foot G y+s • G.e ∈ closedBall (0:E) R from p.1)
      have d := dist_triangle (foot G y) (foot G y+s • G.e) (0:E)
      rw [dist_self_add_right,norm_smul,G.unit,mul_one,Real.norm_eq_abs] at d
      rw [mem_closedBall]
      linarith [abs_le.mpr (show -t ≤ s ∧ s ≤ t from r p),dist_triangle y (foot G y) 0,
        show dist y (foot G y) ≤ 1 by rw [dist_comm,GraphWindow.dist_foot]; exact u]
    simp [v]
  rw [fibres,indicator_of_notMem b]
  exact indicator_nonneg (fun _ _ => by positivity) _

def cost (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (R : ℝ) :=
  volume.real (closedBall (0:E) (R+2)) * 2

theorem bound (q : 0 ≤ t) (R : ℝ) : volume.real (layer G R t) ≤ cost E R * t := by
  rcases le_total t 1 with p|p
  · rw [cost,mul_assoc]
    exact small G q p R
  refine (measureReal_mono (μ := volume) (show layer G R t ⊆ closedBall (0:E) (R+2)
    from inter_subset_left.trans (closedBall_subset_closedBall (by linarith)))
    measure_closedBall_lt_top.ne).trans ?_
  rw [cost,mul_assoc]
  exact le_mul_of_one_le_right measureReal_nonneg (by linarith)

end Continuum.HeightBand
