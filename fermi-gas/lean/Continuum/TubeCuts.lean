module

public import Continuum.GraphTube

/-!
# Stability under cut operations and uniform bounds for half-spaces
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
namespace Continuum.TubeCuts

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {U V : Set E} {R K M t : ℝ} {D : Window E}

theorem combine (h : Thin U R K) (k : Thin V R M) {W : Set E}
    (d : frontier W ⊆ frontier U ∪ frontier V) : Thin W R (K+M) := by
  refine ⟨add_nonneg h.1 k.1,fun t p => ?_⟩
  have i : tube W R t ⊆ tube U R t ∪ tube V R t := by
    rintro x ⟨a,y,b,c⟩
    rcases d b with g|g
    · exact Or.inl ⟨a,y,g,c⟩
    exact Or.inr ⟨a,y,g,c⟩
  have f := ((GraphTube.compact U R t).union (GraphTube.compact V R t)).measure_lt_top
    (μ := volume)
  rw [add_mul]
  exact (measureReal_mono i f.ne).trans
    ((measureReal_union_le _ _).trans (add_le_add (h.2 t p) (k.2 t p)))

theorem inter (h : Thin U R K) (k : Thin V R M) : Thin (U ∩ V) R (K+M) :=
  combine h k ((frontier_inter_subset _ _).trans (union_subset_union
    inter_subset_left inter_subset_right))

theorem union (h : Thin U R K) (k : Thin V R M) : Thin (U ∪ V) R (K+M) :=
  combine h k ((frontier_union_subset _ _).trans (union_subset_union
    inter_subset_left inter_subset_right))

theorem compl (h : Thin U R K) : Thin Uᶜ R K := by simpa only [Thin,tube,frontier_compl] using h

theorem whole (R : ℝ) : Thin (univ : Set E) R 0 := by simp [Thin,tube]

def affine {ν : E} (p : ‖ν‖ = 1) (s : ℝ) : Graph E where
  e := ν
  unit := p
  g x := ⟪ν,x⟫_ℝ - s
  continuous := by fun_prop
  height x t := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,p,one_pow,mul_one]
    ring

theorem hyperplane {ν : E} {s : ℝ} (p : ‖ν‖ = 1)
    (w : ∀ y ∈ frontier U, ⟪ν,y⟫_ℝ = s) (R : ℝ) : Thin U R (HeightBand.cost E R) := by
  refine ⟨by unfold HeightBand.cost; positivity,fun t q => ?_⟩
  refine (measureReal_mono ?_ (HeightBand.finite (affine p s) R t)).trans
    (HeightBand.bound _ q.le _)
  rintro x ⟨a,y,b,d⟩
  refine ⟨mem_closedBall.mpr ((dist_zero_right _).le.trans a),?_⟩
  change |⟪ν,x⟫_ℝ-s| ≤ t
  rw [← w y b,← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rwa [p,one_mul,← dist_eq_norm]

theorem lower {ν : E} (p : ‖ν‖ = 1) (s R : ℝ) :
    Thin {x | ⟪ν,x⟫_ℝ ≤ s} R (HeightBand.cost E R) :=
  hyperplane p (s := s) (fun _ i => frontier_le_subset_eq
    (show Continuous (fun x => ⟪ν,x⟫_ℝ) by fun_prop) continuous_const i) R

theorem below {ν : E} (p : ‖ν‖ = 1) (s R : ℝ) :
    Thin {x | ⟪ν,x⟫_ℝ < s} R (HeightBand.cost E R) :=
  hyperplane p (s := s) (fun _ i => frontier_lt_subset_eq
    (show Continuous (fun x => ⟪ν,x⟫_ℝ) by fun_prop) continuous_const i) R

end Continuum.TubeCuts
