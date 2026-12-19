module

public import Lattice.ColdGrid
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
open scoped Classical Pointwise
open Set MeasureTheory Lattice.Crystal

namespace Lattice.ColdGrid

variable {d : Type*} {N : ℕ}

/-- Half-open subcell of the unit cube corresponding to one residue vector. -/
def cell (r : d → Fin N) : Set (d → ℝ) := offset r '' unitCell

theorem mem_cell_iff (hN : 0 < N) (r : d → Fin N) (x : d → ℝ) :
    x ∈ cell r ↔ ∀ i, ((r i).val : ℝ) ≤ (N : ℝ) * x i ∧ (N : ℝ) * x i < (r i).val + 1 := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · rintro ⟨θ, hθ, rfl⟩ i
    obtain ⟨h0, h1⟩ := Set.mem_pi.mp hθ i (Set.mem_univ i)
    rw [offset_apply, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    exact ⟨by linarith, by linarith⟩
  · intro hx
    let θ : d → ℝ := fun i ↦ (N : ℝ) * x i - (r i).val
    have hθ : θ ∈ unitCell := by
      apply Set.mem_pi.mpr
      intro i _
      change 0 ≤ θ i ∧ θ i < 1
      obtain ⟨ha, hb⟩ := hx i
      dsimp [θ]
      exact ⟨by linarith, by linarith⟩
    refine ⟨θ, hθ, ?_⟩
    funext i
    rw [offset_apply]
    dsimp [θ]
    field_simp
    ring

theorem cell_subset (hN : 0 < N) (r : d → Fin N) : cell r ⊆ unitCell := by
  rintro x ⟨θ,hθ,rfl⟩
  exact offset_mem hN r hθ

theorem cell_measurable [Fintype d] (hN : 0 < N) (r : d → Fin N) : MeasurableSet (cell r) := by
  have he : cell r = Set.pi Set.univ (fun i ↦ (fun y : ℝ ↦ (N : ℝ)*y) ⁻¹' Set.Ico ((r i).val : ℝ) ((r i).val + 1)) := by
    ext x
    rw [mem_cell_iff hN, Set.mem_pi]
    simp
  rw [he]
  exact .pi Set.countable_univ fun _ _ ↦ measurableSet_Ico.preimage (measurable_const.mul measurable_id)

theorem cell_disjoint (hN : 0 < N) : Pairwise (Function.onFun Disjoint (cell (d := d) (N := N))) := by
  intro r s hrs
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hrs
  funext i
  apply Fin.ext
  have hr := (mem_cell_iff hN r x).mp hx i
  have hs := (mem_cell_iff hN s x).mp hy i
  have hfr : ⌊(N : ℝ)*x i⌋ = ((r i).val : ℤ) := Int.floor_eq_iff.mpr (by exact_mod_cast hr)
  have hfs : ⌊(N : ℝ)*x i⌋ = ((s i).val : ℤ) := Int.floor_eq_iff.mpr (by exact_mod_cast hs)
  exact_mod_cast hfr.symm.trans hfs

/-- Every point of the half-open unit cube belongs to exactly one subcell. -/
theorem iUnion_cell (hN : 0 < N) : (⋃ r : d → Fin N, cell r) = unitCell := by
  apply le_antisymm
  · exact Set.iUnion_subset (cell_subset hN)
  · intro x hx
    have hp : 0 < (N : ℝ) := by exact_mod_cast hN
    have hpos (i : d) : 0 ≤ (N : ℝ)*x i := mul_nonneg hp.le ((Set.mem_pi.mp hx i (Set.mem_univ _)).1)
    have hfloor (i : d) : 0 ≤ ⌊(N : ℝ)*x i⌋ := Int.floor_nonneg.mpr (hpos i)
    have hlt (i : d) : ⌊(N : ℝ)*x i⌋ < (N : ℤ) := by
      rw [Int.floor_lt]
      push_cast
      exact mul_lt_of_lt_one_right hp ((Set.mem_pi.mp hx i (Set.mem_univ _)).2)
    let r : d → Fin N := fun i ↦ ⟨⌊(N : ℝ)*x i⌋.toNat, by
      exact_mod_cast (show (⌊(N : ℝ)*x i⌋.toNat : ℤ) < (N : ℤ) from (Int.toNat_of_nonneg (hfloor i)).symm ▸ hlt i)⟩
    apply Set.mem_iUnion.mpr
    refine ⟨r, (mem_cell_iff hN r x).mpr (fun i ↦ ?_)⟩
    have he : ((r i).val : ℝ) = (⌊(N : ℝ)*x i⌋ : ℝ) := by
      change (⌊(N : ℝ)*x i⌋.toNat : ℝ) = _
      exact_mod_cast Int.toNat_of_nonneg (hfloor i)
    rw [he]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

end Lattice.ColdGrid
