module

public import Lattice.LevelBand
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounded continuous periodic functions on the Euclidean lattice lift
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelTaylor

variable {d : Type*} [Fintype d]

def cube : Set (E d) := Set.pi Set.univ (fun _ => Icc (0:ℝ) 1)

omit [Fintype d] in
theorem cube_compact : IsCompact (cube : Set (E d)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

omit [Fintype d] in
theorem representative (x : E d) :
    ∃ y : E d, y ∈ cube ∧ ∃ m : d → ℤ, x = y + latticeCast m := by
  let m := fun i => ⌊x i⌋
  let y := x - latticeCast m
  refine ⟨y,?_,m,by unfold y; abel⟩
  intro i _
  change x i - (⌊x i⌋ : ℤ) ∈ Icc (0:ℝ) 1
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (x i)]⟩

variable {F : Type*} [NormedAddCommGroup F]

omit [Fintype d] in
theorem bounded_periodic {f : E d → F} (hf : Continuous f)
    (hp : ∀ x m, f (x+latticeCast m) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨K,hK⟩ := ((cube_compact (d := d)).image hf.norm).bddAbove
  refine ⟨max K 0,le_max_right _ _,fun x => ?_⟩
  obtain ⟨y,hy,m,rfl⟩ := representative x
  rw [hp]
  exact (hK ⟨y,hy,rfl⟩).trans (le_max_left _ _)

variable [NormedSpace ℝ F]

theorem periodic_fderiv {f : E d → F} (hp : ∀ x m, f (x+latticeCast m) = f x)
    (x : E d) (m : d → ℤ) :
    fderiv ℝ f (x+latticeCast m) = fderiv ℝ f x := by
  have eq : (fun y => f (y+latticeCast m)) = f := funext fun y => hp y m
  have q := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (latticeCast m)
  rw [eq] at q
  exact q.symm

/-- A strict regularity condition on the zero set has a global
positive lower bound on the gradient norm. -/
theorem regular_lower {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (reg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, f x = 0 → c ≤ ‖fderiv ℝ f x‖ := by
  let Z := cube ∩ f ⁻¹' ({0} : Set ℝ)
  have zc : IsCompact Z := cube_compact.inter_right (isClosed_singleton.preimage hf.continuous)
  have cont : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    (hf.continuous_fderiv (by simp)).norm
  by_cases hn : Z.Nonempty
  · obtain ⟨y,hy,hmin⟩ := zc.exists_isMinOn hn cont.continuousOn
    have hz : f y = 0 := hy.2
    refine ⟨‖fderiv ℝ f y‖,norm_pos_iff.mpr (reg y hz),fun x hx => ?_⟩
    obtain ⟨w,hw,m,rfl⟩ := representative x
    rw [hp] at hx
    rw [periodic_fderiv hp]
    exact hmin ⟨hw,hx⟩
  · refine ⟨1,zero_lt_one,fun x hx => ?_⟩
    obtain ⟨w,hw,m,rfl⟩ := representative x
    rw [hp] at hx
    exact (hn ⟨w,hw,hx⟩).elim

end Lattice.LevelTaylor
