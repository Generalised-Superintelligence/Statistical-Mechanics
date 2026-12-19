module

public import Lattice.ColdSurface
public import Lattice.ColdGrid
public import Lattice.ActiveTube

/-!
# Uniform oscillation of the grid-resolved surface entries
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ComplexConjugate
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ColdRank
namespace Lattice.ColdOscillation

variable {d : Type*} [Fintype d] {N : ℕ} {r : ℝ}

theorem grid_distance (hN : 0 < N) (a : d → Fin N) {θ φ : d → ℝ}
    (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell) :
    ‖(WithLp.toLp 2 (ColdGrid.offset a θ-ColdGrid.offset a φ) : EuclideanSpace ℝ d)‖ ≤
      ActiveTube.reach d/(N:ℝ) := by
  have p : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [ColdGrid.offset,ColdGrid.offset,← smul_sub,add_sub_add_left_eq_sub,
    WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    div_eq_mul_inv,mul_comm (ActiveTube.reach d)]
  exact mul_le_mul_of_nonneg_left (ActiveTube.shift_bound θ φ
    ((ActiveTube.unit_bound θ hθ).trans (by norm_num))
    ((ActiveTube.unit_bound φ hφ).trans (by norm_num))) (inv_nonneg.mpr p.le)

theorem link_difference (b : d → ℝ) (p : 0 < r) {w : (d → ℤ) → ℝ}
    (wn : ∀ h, 0 ≤ w h) {t u : d → ℝ} {δ : ℝ} (dn : 0 ≤ δ)
    (a : ∀ h, ‖ColdDecay.c b p t h‖ ≤ w h) (g : ∀ h, ‖ColdDecay.c b p u h‖ ≤ w h)
    (k : ∀ h, ‖ColdDecay.c b p t h-ColdDecay.c b p u h‖ ≤ w h*δ)
    (h j : d → ℤ) :
    ‖ColdResidue.link b p t h j-ColdResidue.link b p u h j‖ ≤ 2*δ*w h*w j := by
  let f := ColdDecay.c b p t
  let v := ColdDecay.c b p u
  change ‖f h*conj (f j)-v h*conj (v j)‖ ≤ _
  have e : f h*conj (f j)-v h*conj (v j) =
      (f h-v h)*conj (f j)+v h*conj (f j-v j) := by
    rw [map_sub]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  refine (add_le_add (mul_le_mul (k h) (a j) (norm_nonneg _) (mul_nonneg (wn h) dn))
    (mul_le_mul (g h) (k j) (norm_nonneg _) (wn h))).trans_eq ?_
  ring

theorem switch_bound {x y : ℂ} {B D : ℝ} (_b : 0 ≤ B) (d : 0 ≤ D)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (h : ‖x-y‖ ≤ D)
    (a c e : Prop) [Decidable a] [Decidable c] [Decidable e] :
    ‖((if a then x else 0)-(if e then x else 0)) -
      ((if c then y else 0)-(if e then y else 0))‖ ≤
      D+(if ¬ (a ↔ c) then B else 0) := by
  have h' : ‖-x+y‖ ≤ D := by rw [show -x+y = -(x-y) by ring,norm_neg]; exact h
  by_cases ha : a <;> by_cases hc : c <;> by_cases he : e <;>
    simp [ha,hc,he] <;> linarith

theorem entry_difference (b : d → ℝ) (p : 0 < r) {U : Set (d → ℝ)}
    (bnd : Bornology.IsBounded U) (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ))
    {w : (d → ℤ) → ℝ} (wn : ∀ h, 0 ≤ w h) {t u : d → ℝ} {δ : ℝ} (dn : 0 ≤ δ)
    (a : ∀ h, ‖ColdDecay.c b p t h‖ ≤ w h) (g : ∀ h, ‖ColdDecay.c b p u h‖ ≤ w h)
    (k : ∀ h, ‖ColdDecay.c b p t h-ColdDecay.c b p u h‖ ≤ w h*δ)
    (z : Index V) :
    ‖ColdSurface.entry b p bnd L V t z-ColdSurface.entry b p bnd L V u z‖ ≤
      2*δ*w z.1.1*w z.1.2 +
        (if ¬ (z.2.val ∈ sites bnd L t ↔ z.2.val ∈ sites bnd L u) then
            w z.1.1*w z.1.2 else 0) :=
  switch_bound (mul_nonneg (wn _) (wn _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) dn) (wn _)) (wn _))
    (ColdResidue.link_bound b p t a _ _) (ColdResidue.link_bound b p u g _ _)
    (link_difference b p wn dn a g k _ _)
    (z.2.val ∈ sites bnd L t) (z.2.val ∈ sites bnd L u) (z.2.val+z.1.1 ∈ sites bnd L 0)

end Lattice.ColdOscillation
