module

public import Lattice.SitePower
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

noncomputable section

open scoped lp InnerProductSpace Classical

namespace Lattice.SitePower

open InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

def tr (T : E →L[ℂ] E) : ℂ := LinearMap.trace ℂ E T.toLinearMap

theorem tr_sub (T U : E →L[ℂ] E) : tr (T - U) = tr T - tr U := by
  simp [tr]

theorem tr_sum {κ : Type*} (s : Finset κ) (T : κ → E →L[ℂ] E) :
    tr (∑ j ∈ s, T j) = ∑ j ∈ s, tr (T j) := by
  simp [tr, ← ContinuousLinearMap.toLinearMapRingHom_apply, map_sum]

theorem tr_mul_comm (T U : E →L[ℂ] E) : tr (T * U) = tr (U * T) := by
  simp only [tr, ContinuousLinearMap.toLinearMap_mul]
  exact LinearMap.trace_mul_comm ℂ _ _

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem tr_comp_comm (T : E →L[ℂ] F) (U : F →L[ℂ] E) :
    tr (U ∘L T) = tr (T ∘L U) := by
  simp only [tr, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.trace_comp_comm' _ _

theorem tr_mul_rankOne (T : E →L[ℂ] E) (x y : E) :
    tr (T * rankOne ℂ x y) = inner ℂ y (T x) := by
  have h : T * rankOne ℂ x y = rankOne ℂ (T x) y := by
    ext z
    simp [rankOne_apply]
  rw [h]
  exact trace_rankOne _ _

/-- Noncommutative telescoping of two powers, with the difference kept in
the middle of each product. -/
theorem pow_diff {R : Type*} [Ring R] (X Y : R) (n : ℕ) :
    X ^ n - Y ^ n = ∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n + 1 - 1 - j)) =
        (∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j)) * Y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have e : n + 1 - 1 - j = (n - 1 - j) + 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [e, pow_succ]
      simp only [mul_assoc]
    rw [h, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [pow_succ X, pow_succ Y]
    noncomm_ring

theorem tr_pow_diff_rankOne (X Y M : E →L[ℂ] E) (x : E)
    (h : X - Y = M * rankOne ℂ x x) (n : ℕ) :
    tr (X ^ n) - tr (Y ^ n) =
      ∑ j ∈ Finset.range n, inner ℂ x ((Y ^ (n - 1 - j) * X ^ j * M) x) := by
  rw [← tr_sub, pow_diff, tr_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [tr_mul_comm, h]
  have e : Y ^ (n - 1 - j) * (X ^ j * (M * rankOne ℂ x x)) =
      (Y ^ (n - 1 - j) * X ^ j * M) * rankOne ℂ x x := by simp only [mul_assoc]
  rw [e, tr_mul_rankOne]

/-- Cyclicity for arbitrary rectangular maps identifies positive-power
traces of the products in opposite orders. -/
theorem tr_rect_pow (T : E →L[ℂ] F) (U : F →L[ℂ] E) (n : ℕ) :
    tr ((U ∘L T) ^ (n + 1)) = tr ((T ∘L U) ^ (n + 1)) := by
  have h (m : ℕ) : T ∘L ((U ∘L T) ^ m) = ((T ∘L U) ^ m) ∘L T := by
    induction m with
    | zero => ext z; simp
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change T ∘L ((U ∘L T) ∘L ((U ∘L T) ^ m)) =
        ((T ∘L U) ∘L ((T ∘L U) ^ m)) ∘L T
      ext z
      change T (U (T (((U ∘L T) ^ m) z))) = T (U (((T ∘L U) ^ m) (T z)))
      exact congrArg (fun v ↦ T (U v)) (congrArg (fun C : E →L[ℂ] F ↦ C z) ih)
  rw [pow_succ', pow_succ]
  change tr (U ∘L T ∘L ((U ∘L T) ^ n)) = tr (((T ∘L U) ^ n) ∘L T ∘L U)
  rw [tr_comp_comm (T ∘L ((U ∘L T) ^ n)) U, h, ContinuousLinearMap.comp_assoc]

end Lattice.SitePower
