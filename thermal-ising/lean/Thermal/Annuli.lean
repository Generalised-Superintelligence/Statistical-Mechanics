module

public import Thermal.Boxes
public import Thermal.PowerCuts
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lattice shells in arbitrary dimension

A shell has integral max-norm n and Euclidean radius between n and dn.
The cardinality bounds are used in opposite directions for the summable
energy and the divergent first moment.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Thermal.Grid

variable {d : ℕ}

def cube (d n : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(n:ℤ)) n)

def shell (d n : ℕ) := (cube d n).filter fun z => width z = n

lemma cube_mem {n : ℕ} {z : Site d} : z ∈ cube d n ↔ width z ≤ n := by
  simp only [cube, Fintype.mem_piFinset, mem_Icc, width, Finset.sup_le_iff, mem_univ, true_implies]
  exact forall_congr' fun _ => by omega

lemma shell_mem {n : ℕ} {z : Site d} : z ∈ shell d n ↔ width z = n := by
  rw [shell, mem_filter, cube_mem]
  exact ⟨And.right, fun h => ⟨h.le,h⟩⟩

lemma partition (z : Site d) : ∃! n : ℕ, z ∈ shell d n := by
  simp [shell_mem]

lemma card_cube (d n : ℕ) : #(cube d n) = (2*n + 1)^d := by
  unfold cube
  rw [Fintype.card_piFinset]
  have eq : #(Icc (-(n:ℤ)) n) = 2*n+1 := by rw [Int.card_Icc]; omega
  simp [eq]

lemma shell_diff {n : ℕ} (p : 0 < n) :
    #(shell d n) = (2*n + 1)^d - (2*n - 1)^d := by
  have eq : shell d n = cube d n \ cube d (n-1) := by
    ext z
    simp only [shell_mem, Finset.mem_sdiff, cube_mem]
    omega
  have sub : cube d (n-1) ⊆ cube d n := by
    intro z hz
    exact cube_mem.mpr ((cube_mem.mp hz).trans (Nat.sub_le ..))
  rw [eq, card_sdiff_of_subset sub, card_cube, card_cube, show 2*(n-1)+1 = 2*n-1 by omega]

theorem shell_count (d : ℕ) [NeZero d] {n : ℕ} (p : 0 < n) :
    n^(d-1) ≤ #(shell d n) ∧ #(shell d n) ≤ d * (3*n)^(d-1) * 2 := by
  have dp := NeZero.pos d
  have l : 2*n-1 ≤ 2*n+1 := by omega
  rw [shell_diff p, ← geom_sum₂_mul_of_le l,
    show (2*n+1)-(2*n-1) = 2 by omega]
  let f i := (2*n-1)^i * (2*n+1)^(d-1-i)
  constructor
  · have u : f 0 ≤ ∑ i ∈ range d, f i :=
      single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr dp)
    have w : n^(d-1) ≤ f 0 := by
      simp only [f, pow_zero, one_mul, Nat.sub_zero]
      exact Nat.pow_le_pow_left (by omega) _
    exact (w.trans u).trans (Nat.le_mul_of_pos_right _ (by norm_num))
  · apply Nat.mul_le_mul_right
    have v (i) (hi : i ∈ range d) : f i ≤ (3*n)^(d-1) := by
      have hd := mem_range.mp hi
      calc
        _ ≤ (3*n)^i * (3*n)^(d-1-i) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by rw [← pow_add]; congr 1; omega
    simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul (range d) f _ v

def xy (z : Site d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => (z i : ℝ)
def rad (z : Site d) := ‖xy z‖

lemma rad_sub (z w : Site d) : rad (z-w) = dist (xy z) (xy w) := by
  unfold rad
  rw [dist_eq_norm]
  congr 1
  ext i
  simp [xy]

lemma rad_nn (z : Site d) : 0 ≤ rad z := norm_nonneg _

private lemma natAbs_real (k : ℤ) : (k.natAbs : ℝ) = ‖(k:ℝ)‖ := by
  rw [Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

lemma radius [NeZero d] {z : Site d} {n : ℕ} (h : z ∈ shell d n) :
    (n:ℝ) ≤ rad z ∧ rad z ≤ (d:ℝ)*n := by
  have w := shell_mem.mp h
  have e (i) : ‖(xy z).ofLp i‖ = ((z i).natAbs : ℝ) := (natAbs_real _).symm
  have upper (i) : ‖(xy z).ofLp i‖ ≤ (n:ℝ) := by
    rw [e, ← w]
    exact_mod_cast le_sup (f := fun u => (z u).natAbs) (mem_univ i)
  constructor
  · obtain ⟨i, hi, top⟩ := exists_max_image univ (fun u => (z u).natAbs) univ_nonempty
    have l : n ≤ (z i).natAbs := w.symm.le.trans (Finset.sup_le_iff.mpr top)
    have a := PiLp.norm_apply_le (xy z) i
    rw [e] at a
    exact (show (n:ℝ) ≤ (z i).natAbs by exact_mod_cast l).trans a
  · apply le_of_sq_le_sq _ (by positivity)
    rw [rad, EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin d, (n:ℝ)^2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (upper i) _
      _ = (d:ℝ) * n^2 := by simp
      _ ≤ _ := by
        rw [mul_pow]
        have dp : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma rad_ge [NeZero d] {z : Site d} (h : z ≠ 0) : 1 ≤ rad z := by
  have pos : 0 < width z := by
    by_contra! hn
    apply h
    funext i
    have hi : (z i).natAbs ≤ 0 :=
      (le_sup (f := fun k => (z k).natAbs) (mem_univ i)).trans hn
    simpa using hi
  exact (show (1:ℝ) ≤ width z by exact_mod_cast pos).trans (radius (shell_mem.mpr rfl)).1

end Thermal.Grid
#print axioms Thermal.Grid.radius
