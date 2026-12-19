module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Arbitrarily small compact neighbourhoods of finitely many prescribed points
-/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Topology
open scoped Classical ContDiff
namespace Lattice.BadBumps

theorem finite_cover (A : Finset ℝ) {U : Set ℝ} (o : IsOpen U)
    (h : (A:Set ℝ) ⊆ U) {ε : ℝ} (p : 0 < ε) :
    ∃ O K : Set ℝ, IsOpen O ∧ IsCompact K ∧ (A:Set ℝ) ⊆ O ∧
      O ⊆ K ∧ K ⊆ U ∧ volume.real K ≤ ε := by
  have g : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U :=
    fun x hx => Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (h hx))
  choose! R rp rU using g
  let δ := ε/(2*((A.card:ℝ)+1))
  have d : 0 < δ := by unfold δ; positivity
  let ρ := fun x => min (R x) δ
  have rpos (x : ℝ) (hx : x ∈ A) : 0 < ρ x := lt_min (rp x hx) d
  let O := ⋃ x ∈ A, ball x (ρ x)
  let K := ⋃ x ∈ A, closedBall x (ρ x)
  refine ⟨O,K,isOpen_iUnion (fun x => isOpen_iUnion (fun _ => isOpen_ball)),
    A.isCompact_biUnion (fun x _ => isCompact_closedBall _ _),?_,?_,?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,mem_ball_self (rpos x hx)⟩⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨y,hy,ball_subset_closedBall hxy⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    exact rU y hy (closedBall_subset_closedBall (min_le_left _ _) hxy)
  refine (measureReal_biUnion_finset_le A _).trans ?_
  calc
    _ ≤ ∑ _x ∈ A, 2*δ := by
      apply Finset.sum_le_sum
      intro x hx
      rw [Real.volume_real_closedBall (rpos x hx).le]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ = (A.card:ℝ)*(2*δ) := by simp [nsmul_eq_mul]
    _ ≤ ε := by
      have k : 0 < 2*((A.card:ℝ)+1) := by positivity
      unfold δ
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ k]
      nlinarith

/-- A smooth function with range in [-1/4,1/4] separates two disjoint
open sign sets. -/
theorem smooth_signs {P N : Set ℝ} (o : IsOpen P) (v : IsOpen N) (h : Disjoint P N) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ 1/4) ∧
      (∀ x ∈ P, 0 < f x) ∧ (∀ x ∈ N, f x < 0) := by
  obtain ⟨g,gs,gc,gr⟩ := o.exists_contDiff_support_eq (n:=⊤)
  obtain ⟨k,ks,kc,kr⟩ := v.exists_contDiff_support_eq (n:=⊤)
  let f := fun x => (g x-k x)/4
  have G (x : ℝ) : g x ∈ Icc 0 1 := gr (mem_range_self x)
  have K (x : ℝ) : k x ∈ Icc 0 1 := kr (mem_range_self x)
  refine ⟨f,(gc.sub kc).div_const _,?_,?_,?_⟩
  · intro x
    rw [abs_le]
    change -(1/4:ℝ) ≤ (g x-k x)/4 ∧ (g x-k x)/4 ≤ 1/4
    constructor <;> linarith [(G x).1,(G x).2,(K x).1,(K x).2]
  · intro x hx
    have a : g x ≠ 0 := by rw [← gs] at hx; exact hx
    have b : k x = 0 := by
      by_contra! c
      apply Set.disjoint_left.mp h hx
      rw [← ks]
      exact c
    have hp : 0 < g x := lt_of_le_of_ne (G x).1 a.symm
    change 0 < (g x-k x)/4
    rw [b,sub_zero]
    positivity
  · intro x hx
    have a : k x ≠ 0 := by rw [← ks] at hx; exact hx
    have b : g x = 0 := by
      by_contra! c
      apply Set.disjoint_left.mp h (show x∈P by rw [← gs]; exact c) hx
    have hp : 0 < k x := lt_of_le_of_ne (K x).1 a.symm
    change (g x-k x)/4 < 0
    rw [b]
    linarith

end Lattice.BadBumps
