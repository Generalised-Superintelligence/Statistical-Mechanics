module

public import Continuum.TubeCuts

/-!
# Translation control from boundary layers
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.GraphTube (Thin tube)
open Continuum.Band (Window)
open Continuum.WindowVariation (Variation vector)
open Continuum.WholeSpace (translate)
namespace Continuum.TubeVariation

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {U V : Set E} {R K M t : ℝ} {D : Window E}

def changeSet (U : Set E) (a : E) := symmDiff U ((fun x => x+a) ⁻¹' U)

theorem identity (D : Window E) (a : E) :
    ‖translate a (vector D)-vector D‖^2 = volume.real (changeSet D.region a) := by
  have m : MeasurableSet (changeSet D.region a) :=
    D.measurable.symmDiff (D.measurable.preimage (by fun_prop))
  rw [WindowVariation.integral,← integral_indicator_one m]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases i : x ∈ D.region <;> by_cases j : x+a ∈ D.region <;>
    simp [ZeroExtension.mark,i,j,changeSet,indicator,mem_symmDiff]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem crossing {x y : E} (a : x ∈ U) (b : y ∉ U) (c : ‖x‖ ≤ R)
    (d : dist y x ≤ t) : x ∈ tube U R t := by
  rcases PatchFlatness.boundary x t U with i|i|⟨z,h,u⟩
  · exact (b (i (mem_closedBall.mpr d))).elim
  · exact (i (mem_closedBall_self ((dist_nonneg (x := y) (y := x)).trans d)) a).elim
  exact ⟨c,z,u,(dist_comm x z).le.trans (mem_closedBall.mp h)⟩

theorem variation (h : Thin D.region R K) (w : D.region ⊆ closedBall (0:E) R) :
    Variation D (2*K) := by
  intro a
  rcases (norm_nonneg a).eq_or_lt with z|p
  · have e : a = 0 := norm_eq_zero.mp z.symm
    rw [identity,e]
    simp [changeSet]
  let V := tube D.region R ‖a‖
  let T := (fun x => x+a) ⁻¹' V
  have sub : changeSet D.region a ⊆ V ∪ T := by
    intro x b
    rcases mem_symmDiff.mp b with ⟨i,j⟩|⟨i,j⟩
    · exact Or.inl (crossing (y := x+a) i j ((dist_zero_right _).ge.trans
        (mem_closedBall.mp (w i))) (by rw [dist_comm,dist_self_add_right]))
    exact Or.inr (crossing (x := x+a) i j ((dist_zero_right _).ge.trans
      (mem_closedBall.mp (w i))) (dist_self_add_right _ _).le)
  have k : volume T = volume V := measure_preimage_add_right _ _ _
  have f : volume V ≠ ∞ := GraphTube.finite _ _ _
  have u : volume (V ∪ T) ≠ ∞ :=
    (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
      ⟨f.lt_top,(k.trans_ne f).lt_top⟩)).ne
  rw [identity]
  refine (measureReal_mono sub u).trans ((measureReal_union_le V T).trans ?_)
  have e : volume.real T = volume.real V := congrArg ENNReal.toReal k
  rw [e,show 2*K*‖a‖ = K*‖a‖+K*‖a‖ by ring]
  exact add_le_add (h.2 _ p) (h.2 _ p)

theorem smooth (s : Smooth D.region) : ∃ K, Variation D K := by
  obtain ⟨R,w⟩ := D.bounded.exists_norm_le
  obtain ⟨_,h⟩ := GraphTube.thin D.bounded s R
  exact ⟨_,variation h fun x i => mem_closedBall.mpr ((dist_zero_right x).le.trans (w x i))⟩

end Continuum.TubeVariation
