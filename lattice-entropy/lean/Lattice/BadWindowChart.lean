module

public import Lattice.BadWindowBase
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Coordinate graphs with globally exact height coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical ENat
open Continuum.GraphWindow
namespace Lattice.BadWindow

def coord (i : Fin 2) (z : E) := z.ofLp i

theorem coord_continuous (i : Fin 2) : Continuous (coord i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

theorem coord_smooth (i : Fin 2) : ContDiff ℝ (↑(⊤ : ℕ∞)) (coord i) :=
  (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i).comp PiLp.contDiff_ofLp

def axis (i : Fin 2) : E := EuclideanSpace.single i 1

theorem axis_unit (i : Fin 2) : ‖axis i‖ = 1 := by
  rw [axis,EuclideanSpace.single,PiLp.norm_single]
  norm_num

theorem coord_shift_same (i : Fin 2) (z : E) (s : ℝ) :
    coord i (z+s • axis i) = coord i z+s := by
  simp [coord,axis,EuclideanSpace.single]

theorem coord_shift_other {i j : Fin 2} (hij : i ≠ j) (z : E) (s : ℝ) :
    coord j (z+s • axis i) = coord j z := by
  simp [coord,axis,EuclideanSpace.single,
    Ne.symm hij]

def above (i j : Fin 2) (hij : i ≠ j) (h : ℝ → ℝ) (c : Continuous h) : Graph E where
  e := axis i
  unit := axis_unit i
  g := fun z => coord i z-h (coord j z)
  continuous := (coord_continuous i).sub (c.comp (coord_continuous j))
  height := by
    intro z s
    rw [coord_shift_same,coord_shift_other hij]
    ring

def below (i j : Fin 2) (hij : i ≠ j) (h : ℝ → ℝ) (c : Continuous h) : Graph E where
  e := -axis i
  unit := by rw [norm_neg,axis_unit]
  g := fun z => h (coord j z)-coord i z
  continuous := (c.comp (coord_continuous j)).sub (coord_continuous i)
  height := by
    intro z s
    rw [smul_neg,← neg_smul,coord_shift_same,coord_shift_other hij]
    ring

theorem above_smooth (i j : Fin 2) (hij : i ≠ j) {h : ℝ → ℝ} (c : Continuous h)
    (z : E) (s : ContDiffAt ℝ (↑(⊤ : ℕ∞)) h (coord j z)) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (above i j hij h c).g z :=
  (coord_smooth i).contDiffAt.sub (s.comp z (coord_smooth j).contDiffAt)

theorem below_smooth (i j : Fin 2) (hij : i ≠ j) {h : ℝ → ℝ} (c : Continuous h)
    (z : E) (s : ContDiffAt ℝ (↑(⊤ : ℕ∞)) h (coord j z)) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (below i j hij h c).g z :=
  (s.comp z (coord_smooth j).contDiffAt).sub (coord_smooth i).contDiffAt

def upper (f : ℝ → ℝ) (x : ℝ) := shearHeight f x-2+Real.sqrt (4-x^2)

def lower (f : ℝ → ℝ) (x : ℝ) := shearHeight f x-2-Real.sqrt (4-x^2)

theorem upper_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (upper f) :=
  ((height_continuous hf).sub continuous_const).add
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))

theorem lower_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (lower f) :=
  ((height_continuous hf).sub continuous_const).sub
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))

theorem upper_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    {x : ℝ} (h : |x| < 2) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (upper f) x :=
  ((height_smooth hf).contDiffAt.sub contDiffAt_const).add (sqrt_smooth h)

theorem lower_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    {x : ℝ} (h : |x| < 2) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (lower f) x :=
  ((height_smooth hf).contDiffAt.sub contDiffAt_const).sub (sqrt_smooth h)

theorem ends_order (f : ℝ → ℝ) {x : ℝ} (h : |x| < 2) : lower f x < upper f x := by
  unfold lower upper
  linarith [Real.sqrt_pos.2 (radicand_pos h)]

theorem boundary_eq {f : ℝ → ℝ} (hf : Continuous f) {z : E}
    (h : z ∈ frontier (Atoms.region (domain f))) :
    coord 0 z ^ 2 + (coord 1 z - shearHeight f (coord 0 z)+2)^2 = 4 := by
  have op := Atoms.opened (domain_open hf)
  rw [op.frontier_eq] at h
  have q : Continuous (fun z : E => quadratic f z.ofLp) :=
    (quadratic_continuous hf).comp (PiLp.continuous_ofLp 2 _)
  have le : closure (Atoms.region (domain f)) ⊆ {z : E | quadratic f z.ofLp ≤ 4} :=
    closure_minimal (fun z hz => (show quadratic f z.ofLp < 4 from hz).le)
      (isClosed_le q continuous_const)
  exact le_antisymm (le h.1) (le_of_not_gt h.2)

theorem boundary_coord {f : ℝ → ℝ} (hf : Continuous f) {z : E}
    (h : z ∈ frontier (Atoms.region (domain f))) : |coord 0 z| ≤ 2 := by
  have q := boundary_eq hf h
  by_contra! e
  have sq := pow_lt_pow_left₀ e (by norm_num : 0 ≤ (2:ℝ)) (by norm_num : 2 ≠ 0)
  rw [sq_abs] at sq
  nlinarith [sq_nonneg (coord 1 z - shearHeight f (coord 0 z)+2)]

theorem vertical_mem (f : ℝ → ℝ) (z : E) (h : |coord 0 z| < 2) :
    z ∈ Atoms.region (domain f) ↔
      lower f (coord 0 z) < coord 1 z ∧ coord 1 z < upper f (coord 0 z) := by
  have hs := Real.sq_sqrt (radicand_pos h).le
  have hn := Real.sqrt_nonneg (4-coord 0 z^2)
  change coord 0 z ^ 2 + (coord 1 z - shearHeight f (coord 0 z)+2)^2 < 4 ↔ _
  have eq : coord 0 z ^ 2 + (coord 1 z - shearHeight f (coord 0 z)+2)^2 < 4 ↔
      (coord 1 z - shearHeight f (coord 0 z)+2)^2 < Real.sqrt (4-coord 0 z^2)^2 := by
    rw [hs]
    constructor <;> intro e <;> linarith
  rw [eq,sq_lt_sq,abs_of_nonneg hn,abs_lt]
  unfold lower upper
  constructor
  · intro a
    exact ⟨by linarith [a.1],by linarith [a.2]⟩
  · intro a
    exact ⟨by linarith [a.1],by linarith [a.2]⟩

theorem vertical_boundary {f : ℝ → ℝ} (hf : Continuous f) {z : E}
    (hz : z ∈ frontier (Atoms.region (domain f))) (hx : |coord 0 z| < 2) :
    coord 1 z = upper f (coord 0 z) ∨ coord 1 z = lower f (coord 0 z) := by
  have eq := boundary_eq hf hz
  have hs := Real.sq_sqrt (radicand_pos hx).le
  have e : (coord 1 z - shearHeight f (coord 0 z)+2)^2 =
      Real.sqrt (4-coord 0 z^2)^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with t|t
  · left
    unfold upper
    linarith
  · right
    unfold lower
    linarith

end Lattice.BadWindow
#print axioms Lattice.BadWindow.vertical_boundary
