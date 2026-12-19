module

public import Continuum.NormalMix

/-!
# First comparing a single width increment and then all tangential ones
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin)
open Continuum.Band (Window move)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.WindowVariation (Variation)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthOperator (Valid applyAll slope delta)
open Continuum.WidthChange (Curvature second)
open Continuum.AxisSection (axis sectionValue)
open Continuum.NormalMix (energy)
open Continuum.FaceScale (density)
namespace Continuum.NormalDifference

variable {ι : Type*} {i j : ι} {M : ℝ} {F G : (ι → ℝ) → ℝ}

theorem commute (h : i ≠ j) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    slope i 1 (slope j 1 F) x = slope j 1 (slope i 1 F) x := by
  simp only [WidthOperator.slope,div_one,update_comm h]
  ring

theorem bound (l : List ι) (k : i ∈ l) (m : 0 ≤ M)
    (h : ∀ w, Valid w → |slope i 1 F w| ≤ M) :
    |delta l 1 F 0| ≤ 2^l.length * M := by
  induction l generalizing M F with
  | nil => simp at k
  | cons j l ih =>
    rw [delta,List.length_cons,pow_succ,mul_assoc]
    by_cases x : i = j
    · subst j
      exact (SurfaceModel.sum_bound _ h WidthOperator.zero).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    apply ih (List.mem_of_ne_of_mem x k) (by positivity)
    intro w a
    rw [commute x]
    have p := h _ (WidthOperator.change a j (t := 2*1) (by constructor <;> norm_num))
    have q := h _ (WidthOperator.change a j (t := 1) (by constructor <;> norm_num))
    rw [WidthOperator.slope,div_one,two_mul M]
    exact (abs_sub _ _).trans (add_le_add p q)

theorem all [Fintype ι] (i : ι) (m : 0 ≤ M)
    (h : ∀ w, Valid w → |slope i 1 F w - slope i 1 G w| ≤ M) :
    |applyAll F - applyAll G| ≤ 2^Fintype.card ι * M := by
  have j (w : ι → ℝ) (k : Valid w) : |slope i 1 (F-G) w| ≤ M := by
    have e : slope i 1 (F-G) w = slope i 1 F w - slope i 1 G w := by
      simp only [WidthOperator.slope,Pi.sub_apply]
      ring
    rw [e]
    exact h w k
  have g := bound Finset.univ.toList (i:=i) (by simp) m j
  rw [WidthOperator.sub,Finset.length_toList,Finset.card_univ] at g
  exact g

end Continuum.NormalDifference
