module

public import Thermal.Replica

/-!
# The uniform mode in a box

The row sum of the positive comparison need not be constant near the boundary.
The estimate only charges its total shortfall. The comparison kernel may also
differ from the damped physical coupling by an absolutely summable error,
including the entire diagonal.
-/

@[expose] public section
noncomputable section
open Finset
namespace Thermal.Replica

open Cuts
variable {ι : Type*} [Fintype ι]
variable (P : ι → ι → ℝ) (A : ℝ)

def shortfall := ∑ i, (A - ∑ j, P i j)

private lemma row_identity (symm : ∀ i j, P i j = P j i) (v : ι → ℝ) (u : ℝ) :
    (∑ i, ∑ j, P i j * (v i - u) * (v j - u)) =
      (∑ i, ∑ j, P i j * (v i * v j)) -
        ∑ i, (∑ j, P i j) * (2 * u * v i - u^2) := by
  have eq :
      (∑ i, ∑ j, P i j * (u * v j)) = (∑ i, ∑ j, P i j * (u * v i)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm j i]
  have term (i j) :
      P i j * (v i - u) * (v j - u) =
        P i j * (v i * v j) - P i j * (2 * u * v i - u^2) +
        P i j * (u * v i) - P i j * (u * v j) := by ring
  simp only [term, sum_sub_distrib, sum_add_distrib, sum_mul, eq, add_sub_cancel_right]

private lemma lower (symm : ∀ i j, P i j = P j i) (pos : Positive P)
    (row : ∀ i, ∑ j, P i j ≤ A) (v : ι → ℝ) (small : ∀ i, |v i| ≤ 2) (u : ℝ) :
    (2 * A * u) * (∑ i, v i) - (Fintype.card ι : ℝ) * A * u^2 - 4 * shortfall P A ≤
    ∑ i, ∑ j, P i j * (v i * v j) := by
  have h := pos (fun i => v i - u)
  rw [row_identity P symm v u] at h
  refine le_trans ?_ (sub_nonneg.mp h)
  have c : (Fintype.card ι : ℝ) * A * u^2 = ∑ _i : ι, A * u^2 := by
    simp [mul_assoc]
  rw [c]
  simp only [shortfall, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have hv : (v i)^2 ≤ 4 := by
    nlinarith [sq_abs (v i), small i, abs_nonneg (v i)]
  have err : 0 ≤ 4 - (2*u*v i - u^2) := by nlinarith [sq_nonneg (u-v i)]
  linarith only [mul_nonneg (sub_nonneg.mpr (row i)) err]

variable [DecidableEq ι] [Nonempty ι]
variable (J : ι → ι → ℝ) (β a b : ℝ)

theorem lower_average (symm : ∀ i j, P i j = P j i) (pos : Positive P)
    (row : ∀ i, ∑ j, P i j ≤ A) :
    (Fintype.card ι : ℝ) * A * (mean J β b - mean J β a)^2 - 4 * shortfall P A ≤
    ∑ i, ∑ j, P i j * corr J β a b i j := by
  let u := mean J β b - mean J β a
  have h := Gibbs.mono β (combined J a b)
    (fun x => lower P A symm pos row (D x) (D_abs x) u)
  rw [Gibbs.sub, Gibbs.sub, Gibbs.scale, moment, Gibbs.const, Gibbs.const] at h
  have id : (2 * A * u) * ((Fintype.card ι : ℝ) * (mean J β b - mean J β a)) -
      (Fintype.card ι : ℝ)*A*u^2 = (Fintype.card ι : ℝ) * A * u^2 := by unfold u; ring
  rw [id] at h
  simp only [Gibbs.total, Gibbs.scale] at h
  exact h

theorem upper_average {R : ℝ} (r : 0 < R) (temp : 0 < β)
    {k : ι → ι → ℝ} (ok : Admissible k) :
    (∑ i, ∑ j, P i j * corr J β a b i j) ≤
    R * (2 * (b - a) * ((Fintype.card ι : ℝ) * (mean J β b - mean J β a))) +
    4 * ∑ i, ∑ j, |P i j - R * (J i j * (1 - k i j))| := by
  have h := mul_le_mul_of_nonneg_left (averaged J β a b temp ok) r.le
  refine le_trans ?_ (add_le_add_left h _)
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let z := P i j - R * (J i j * (1-k i j))
  have test := mul_le_mul_of_nonneg_left (corr_abs J β a b i j) (abs_nonneg z)
  rw [← abs_mul] at test
  have t := (le_abs_self _).trans test
  unfold z at t
  linarith only [t]

theorem finite_estimate {R C e : ℝ} (r : 0 < R) (temp : 0 < β)
    {k : ι → ι → ℝ} (ok : Admissible k)
    (symm : ∀ i j, P i j = P j i) (pos : Positive P)
    (row : ∀ i, ∑ j, P i j ≤ A)
    (boundary : shortfall P A ≤ (Fintype.card ι : ℝ) * e)
    (repair : (∑ i, ∑ j, |P i j - R * (J i j * (1 - k i j))|) ≤
      (Fintype.card ι : ℝ) * C) :
    A * (mean J β b - mean J β a)^2 ≤
      4*C + 2*R*(b-a)*(mean J β b - mean J β a) + 4*e := by
  have l := lower_average P A J β a b symm pos row
  have h := upper_average P J β a b r temp ok
  apply le_of_mul_le_mul_left _ (size (ι := ι))
  linarith only [l, h, boundary, repair]

end Thermal.Replica
#print axioms Thermal.Replica.finite_estimate
