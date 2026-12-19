module

public import Continuum.GraphArea

/-!
# Spatial layers supported near a smooth boundary
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.GraphAtlas (Atlas)
open Continuum.GraphTaylor (normal)
open Continuum.HeightIntegral (strip fibres)
open Continuum.GraphTube (tube Thin)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.GraphWeights (Good Partition)
open Continuum.SurfacePatch (base direction jac weight)
namespace Continuum.GraphLayer

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

structure Layer (U : Set E) (R t M : ℝ) (F : E → ℝ) : Prop where
  measured : Measurable F
  int : Integrable F
  bound : ∀ z, |F z| ≤ M
  near : ∀ z, F z ≠ 0 → ∃ x ∈ frontier U, dist z x ≤ t*R

def width (P : Patch U) (R : ℝ) := (P.K:ℝ)*R
def segment (P : Patch U) (R : ℝ) := Icc (-(width P R)) (width P R)
def line (P : Patch U) (t : ℝ) (y : E) (s : ℝ) := foot P.G y + (t*s) • P.G.e

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lip (h : Good P f) (i : f z ≠ 0) (p : t*width P R ≤ P.r)
    (n : ∃ x ∈ frontier U, dist z x ≤ t*R) :
    |P.G.g z| ≤ t*width P R ∧ foot P.G z ∈ closedBall P.x (3*P.r) := by
  obtain ⟨y,k,l⟩ := n
  have q := P.pos
  have s : dist z P.x < 2*P.r := lt_of_not_ge (fun g => i (h.zero z g))
  have e : t*R ≤ t*width P R := calc
    _ ≤ (P.K:ℝ)*(t*R) :=
      le_mul_of_one_le_left (dist_nonneg.trans l) P.one
    _ = _ := by unfold width; ring
  have a : z ∈ ball P.x (8*P.r) := mem_ball.mpr (by linarith)
  have b : y ∈ ball P.x (8*P.r) :=
    mem_ball.mpr (by linarith [dist_triangle y z P.x,dist_comm y z])
  have w := P.lip.dist_le_mul z a y b
  rw [GraphTaylor.vanish P b k,Real.dist_eq,sub_zero] at w
  have c := w.trans (mul_le_mul_of_nonneg_left l P.K.coe_nonneg)
  rw [show (P.K:ℝ)*(t*R) = t*width P R by unfold width;ring] at c
  refine ⟨c,mem_closedBall.mpr ?_⟩
  have d := dist_triangle (foot P.G z) z P.x
  rw [GraphWindow.dist_foot] at d
  linarith

theorem support (v : Layer U R t M F) (h : Good P f)
    (p : t*width P R ≤ P.r) :
    Function.support (fibres P.G (fun z => f z * F z)) ⊆ base P := by
  intro y a
  change fibres P.G (fun z => f z * F z) y ≠ 0 at a
  rw [fibres] at a
  by_cases l : y ∈ strip P.G
  · refine ⟨l,?_⟩
    rw [indicator_of_mem l] at a
    by_contra k
    apply a
    have w (s : ℝ) : f (foot P.G y+s • P.G.e)*F (foot P.G y+s • P.G.e) = 0 := by
      by_contra j
      obtain ⟨i,b⟩ := mul_ne_zero_iff.mp j
      have m := (lip h i p (v.near _ b)).2
      rw [GraphWindow.foot_shift,GraphWindow.foot,GraphWindow.level,neg_zero,zero_smul,add_zero] at m
      exact k m
    simp only [w,integral_zero]
  exact (a (indicator_of_notMem l _)).elim

theorem cutoff (u : 0 < t) (v : Layer U R t M F) (h : Good P f)
    (p : t*width P R ≤ P.r) (y : E) (s : ℝ) (l : s ∉ segment P R) :
    f (line P t y s)*F (line P t y s) = 0 := by
  by_contra j
  obtain ⟨i,b⟩ := mul_ne_zero_iff.mp j
  have m := (lip h i p (v.near _ b)).1
  rw [line,P.G.height,GraphWindow.level,zero_add,abs_mul,abs_of_pos u] at m
  exact l (abs_le.mp (le_of_mul_le_mul_left m u))

end Continuum.GraphLayer
