module

public import Lattice.BadWindowChart

/-!
# Smooth bounded connected windows with arbitrary prescribed upper graph
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical ENat
open Continuum.GraphWindow
namespace Lattice.BadWindow

def SmoothInfinite (U : Set E) : Prop :=
  ∀ z ∈ frontier U, ∃ G : Graph E,
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) G.g z ∧ ∀ᶠ w in 𝓝 z, (w ∈ U ↔ G.g w < 0)

theorem vertical_chart {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {z : E}
    (hz : z ∈ frontier (Atoms.region (domain f))) (hx : |coord 0 z| < 2) :
    ∃ G : Graph E, ContDiffAt ℝ (↑(⊤ : ℕ∞)) G.g z ∧
      ∀ᶠ w in 𝓝 z, (w ∈ Atoms.region (domain f) ↔ G.g w < 0) := by
  have he : ∀ᶠ w in 𝓝 z, |coord 0 w| < 2 :=
    ((coord_continuous 0).abs.continuousAt).eventually_lt continuousAt_const hx
  rcases vertical_boundary hf.continuous hz hx with h|h
  · refine ⟨above 1 0 (by decide) (upper f) (upper_cont hf.continuous),
      above_smooth 1 0 (by decide) _ z (upper_smooth hf hx),?_⟩
    have lower_at : lower f (coord 0 z) < coord 1 z := by rw [h]; exact ends_order f hx
    have ev : ∀ᶠ w in 𝓝 z, lower f (coord 0 w) < coord 1 w :=
      ((lower_cont hf.continuous).comp (coord_continuous 0)).continuousAt.eventually_lt
        (coord_continuous 1).continuousAt lower_at
    filter_upwards [he,ev] with w hw hl
    change _ ↔ coord 1 w-upper f (coord 0 w) < 0
    rw [vertical_mem f w hw,and_iff_right hl,sub_lt_zero]
  · refine ⟨below 1 0 (by decide) (lower f) (lower_cont hf.continuous),
      below_smooth 1 0 (by decide) _ z (lower_smooth hf hx),?_⟩
    have upper_at : coord 1 z < upper f (coord 0 z) := by rw [h]; exact ends_order f hx
    have ev : ∀ᶠ w in 𝓝 z, coord 1 w < upper f (coord 0 w) :=
      (coord_continuous 1).continuousAt.eventually_lt
        ((upper_cont hf.continuous).comp (coord_continuous 0)).continuousAt upper_at
    filter_upwards [he,ev] with w hw hu
    change _ ↔ lower f (coord 0 w)-coord 1 w < 0
    rw [vertical_mem f w hw,and_iff_left hu,sub_lt_zero]

def rightSide (y : ℝ) : ℝ := Real.sqrt (4-(y+2)^2)

def leftSide (y : ℝ) : ℝ := -rightSide y

theorem right_cont : Continuous rightSide :=
  Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.add continuous_const).pow 2))

theorem left_cont : Continuous leftSide := right_cont.neg

theorem right_smooth {y : ℝ} (hy : |y+2| < 2) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) rightSide y :=
  (show ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => 4-(t+2)^2) y by fun_prop).sqrt
    (radicand_pos hy).ne'

theorem left_smooth {y : ℝ} (hy : |y+2| < 2) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) leftSide y := (right_smooth hy).neg

theorem right_nonnegative (y : ℝ) : 0 ≤ rightSide y := Real.sqrt_nonneg _

theorem left_nonpositive (y : ℝ) : leftSide y ≤ 0 := neg_nonpos.mpr (right_nonnegative y)

theorem side_mem (f : ℝ → ℝ) (z : E) (hx : 3/2 ≤ |coord 0 z|)
    (hy : |coord 1 z+2| < 2) :
    z ∈ Atoms.region (domain f) ↔
      leftSide (coord 1 z) < coord 0 z ∧ coord 0 z < rightSide (coord 1 z) := by
  have hs : rightSide (coord 1 z) ^ 2 = 4-(coord 1 z+2)^2 :=
    Real.sq_sqrt (radicand_pos hy).le
  change coord 0 z ^ 2 +(coord 1 z-shearHeight f (coord 0 z)+2)^2 < 4 ↔ _
  rw [height_zero f hx,sub_zero]
  have e : coord 0 z ^ 2 + (coord 1 z+2)^2 < 4 ↔
      coord 0 z ^ 2 < rightSide (coord 1 z)^2 := by
    rw [hs]
    constructor <;> intro g <;> linarith
  rw [e,sq_lt_sq,abs_of_nonneg (right_nonnegative _),abs_lt]
  rfl

theorem side_center {f : ℝ → ℝ} (hf : Continuous f) {z : E}
    (hz : z ∈ frontier (Atoms.region (domain f))) (hx : |coord 0 z| = 2) :
    coord 1 z = -2 := by
  have eq := boundary_eq hf hz
  have e : coord 0 z ^ 2 = 4 := by
    rw [← sq_abs,hx]
    norm_num
  rw [height_zero f (by rw [hx]; norm_num),sub_zero,e] at eq
  nlinarith

theorem side_chart {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {z : E}
    (hz : z ∈ frontier (Atoms.region (domain f))) (hx : |coord 0 z| = 2) :
    ∃ G : Graph E, ContDiffAt ℝ (↑(⊤ : ℕ∞)) G.g z ∧
      ∀ᶠ w in 𝓝 z, (w ∈ Atoms.region (domain f) ↔ G.g w < 0) := by
  have hy := side_center hf.continuous hz hx
  have hy' : |coord 1 z+2| < 2 := by rw [hy]; norm_num
  have ey : ∀ᶠ w in 𝓝 z, |coord 1 w+2| < 2 :=
    (((coord_continuous 1).add continuous_const).abs.continuousAt).eventually_lt
      continuousAt_const hy'
  rcases (abs_eq (by norm_num : 0 ≤ (2:ℝ))).mp hx with h|h
  · refine ⟨above 0 1 (by decide) rightSide right_cont,
      above_smooth 0 1 (by decide) right_cont z (right_smooth hy'),?_⟩
    have ex : ∀ᶠ w in 𝓝 z, 3/2 < coord 0 w :=
      continuousAt_const.eventually_lt (coord_continuous 0).continuousAt (by rw [h]; norm_num)
    filter_upwards [ex,ey] with w hw hyw
    have ax : 3/2 ≤ |coord 0 w| := by
      rw [abs_of_pos (by linarith : 0 < coord 0 w)]
      exact hw.le
    have lx : leftSide (coord 1 w) < coord 0 w := by linarith [left_nonpositive (coord 1 w)]
    change _ ↔ coord 0 w-rightSide (coord 1 w) < 0
    rw [side_mem f w ax hyw,and_iff_right lx,sub_lt_zero]
  · refine ⟨below 0 1 (by decide) leftSide left_cont,
      below_smooth 0 1 (by decide) left_cont z (left_smooth hy'),?_⟩
    have ex : ∀ᶠ w in 𝓝 z, coord 0 w < -(3/2) :=
      (coord_continuous 0).continuousAt.eventually_lt continuousAt_const (by rw [h]; norm_num)
    filter_upwards [ex,ey] with w hw hyw
    have ax : 3/2 ≤ |coord 0 w| := by
      rw [abs_of_neg (by linarith : coord 0 w < 0)]
      linarith
    have rx : coord 0 w < rightSide (coord 1 w) := by linarith [right_nonnegative (coord 1 w)]
    change _ ↔ leftSide (coord 1 w)-coord 0 w < 0
    rw [side_mem f w ax hyw,and_iff_left rx,sub_lt_zero]

/-- Every boundary point has a globally continuous graph defining
function which is C-infinity in a neighborhood of that point. -/
theorem domain_smooth_inf {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    SmoothInfinite (Atoms.region (domain f)) := by
  intro z hz
  have b := boundary_coord hf.continuous hz
  rcases lt_or_eq_of_le b with h|h
  · exact vertical_chart hf hz h
  · exact side_chart hf hz h

theorem domain_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    Smooth (Atoms.region (domain f)) := by
  intro z hz
  obtain ⟨G,h,s⟩ := domain_smooth_inf hf z hz
  exact ⟨G,h.of_le (by norm_num),s⟩

/-- Arbitrary bounded smooth height data can be realized exactly on the
unit strip by a bounded connected smooth open window. -/
theorem exists_window (f : ℝ → ℝ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (h : ∀ x, |f x| ≤ 1/4) :
    ∃ D : Set X, IsOpen D ∧ Bornology.IsBounded D ∧ IsConnected D ∧
      Smooth (Atoms.region D) ∧ SmoothInfinite (Atoms.region D) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (-1:ℝ) 1, (![x,y] ∈ D ↔ y < f x)) :=
  ⟨domain f,domain_open hf.continuous,domain_bounded hf.continuous,
    domain_connected hf.continuous,domain_smooth hf,domain_smooth_inf hf,strip h⟩

end Lattice.BadWindow
#print axioms Lattice.BadWindow.exists_window
#print axioms Lattice.BadWindow.domain_smooth_inf
