module

public import Thermal.KernelMixing
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Positive matrices on a possibly infinite set

Use the same finite-sum bound in both directions. This avoids
stationarity assumptions on the approximating matrices.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Thermal.MatrixMass

variable {I : Type} {A B : I → I → ℝ} {a b : ℝ}

structure Bound (A : I → I → ℝ) (a : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  row : ∀ i (S : Finset I), ∑ j ∈ S, A i j ≤ a
  col : ∀ j (S : Finset I), ∑ i ∈ S, A i j ≤ a

theorem enlarge (p : Bound A a) (q : a ≤ b) : Bound A b :=
  ⟨p.nn,fun i S => (p.row i S).trans q,fun i S => (p.col i S).trans q⟩

theorem entry (p : Bound A a) (i j : I) : A i j ≤ a := by
  simpa only [sum_singleton] using p.row i {j}

theorem add (p : Bound A a) (q : Bound B b) : Bound (fun i j => A i j + B i j) (a+b) := by
  refine ⟨fun i j => add_nonneg (p.nn i j) (q.nn i j),fun i S => ?_,fun j S => ?_⟩
  · rw [sum_add_distrib]
    exact add_le_add (p.row i S) (q.row i S)
  · rw [sum_add_distrib]
    exact add_le_add (p.col j S) (q.col j S)

theorem scale (p : Bound A a) (q : 0 ≤ b) : Bound (fun i j => b * A i j) (b*a) := by
  refine ⟨fun i j => mul_nonneg q (p.nn i j),fun i S => ?_,fun j S => ?_⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (p.row i S) q
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (p.col j S) q

theorem transpose (p : Bound A a) : Bound (fun i j => A j i) a :=
  ⟨fun i j => p.nn j i,p.col,p.row⟩

theorem empty (p : 0 ≤ a) : Bound (fun _ _ : I => 0) a :=
  ⟨fun _ _ => le_rfl,fun _ _ => by simpa only [sum_const_zero] using p,fun _ _ => by simpa only [sum_const_zero] using p⟩

def product (S : Finset I) (A B : I → I → ℝ) (i j : I) := ∑ k ∈ S, A i k * B k j

theorem multiply (p : Bound A a) (q : Bound B b) (v : 0 ≤ a) (w : 0 ≤ b) (S : Finset I) :
    Bound (product S A B) (a*b) := by
  refine ⟨fun i j => sum_nonneg fun k _ => mul_nonneg (p.nn i k) (q.nn k j),?_,?_⟩
  · intro i T
    unfold product
    rw [sum_comm]
    simp only [← mul_sum]
    refine le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (q.row k T) (p.nn i k)) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (p.row i S) w
  · intro j T
    unfold product
    rw [sum_comm]
    simp only [← sum_mul]
    refine le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (p.col k T) (q.nn k j)) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (q.col j S) v

theorem grow {S T : Finset I} (e : S ⊆ T) (p : Bound A a) (q : Bound B b)
    {C : I → I → ℝ} (u : C ≤ B) : product S A C ≤ product T A B := by
  intro i j
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg e
    (f := fun k => A i k * B k j) (fun k _ _ => mul_nonneg (p.nn i k) (q.nn k j)))
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (u k j) (p.nn i k)

theorem rows (p : Bound A a) (i : I) : Summable (A i) := summable_of_sum_le (p.nn i) (p.row i)

def kernel (p : Bound A a) : KernelMixing.Kernel I := ⟨A,p.nn,rows p⟩

theorem limit {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → I → I → ℝ}
    (p : ∀ n, Bound (f n) a) (q : ∀ i j, Tendsto (fun n => f n i j) l (𝓝 (A i j))) :
    Bound A a := by
  refine ⟨fun i j => ge_of_tendsto (q i j) (Eventually.of_forall fun n => (p n).nn i j),?_,?_⟩
  · intro i S
    exact le_of_tendsto (tendsto_finsetSum S fun j _ => q i j)
      (Eventually.of_forall fun n => (p n).row i S)
  · intro j S
    exact le_of_tendsto (tendsto_finsetSum S fun i _ => q i j)
      (Eventually.of_forall fun n => (p n).col j S)

variable [DecidableEq I]

def dirac (i j : I) : ℝ := if i = j then 1 else 0

theorem identity : Bound (dirac (I := I)) 1 := by
  refine ⟨fun i j => by unfold dirac; split <;> norm_num,fun i S => ?_,fun j S => ?_⟩
  · simp only [dirac,sum_ite_eq]
    split <;> norm_num
  · simp only [dirac,sum_ite_eq']
    split <;> norm_num

end Thermal.MatrixMass
