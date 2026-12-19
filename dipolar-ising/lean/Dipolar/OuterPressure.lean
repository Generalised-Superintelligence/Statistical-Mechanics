module

public import Dipolar.SurfaceSplit
public import Thermal.SourceCost

/-!
# A surface error for a source entering from outside a region

The estimate separates two inputs from the restricted ensemble. One
bounds the discrepancy of the zero-source means from their bulk value.
The other bounds the covariance row sums along the interpolation.
The source is already multiplied by the inverse temperature.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.SurfaceLeak Thermal.SourceTilt Thermal.SourceCost
namespace Dipolar.OuterPressure

variable {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
variable {D : Finset Site} {d : ι → Site} {c : ι → ℝ}

theorem norm (u : ∀ a, 0 ≤ c a) (v : Summable (moment d c))
    (f : D → ℝ) (l : ∀ i : D, |f i| ≤ field D d c i) :
    ∑ i, (f i)^2 ≤ (∑' a, moment d c a)^2 * perimeter D := by
  apply le_trans _ (square u v D)
  rw [← sum_attach D]
  exact sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (l i)).1 (abs_le.mp (l i)).2

theorem root (u : ∀ a, 0 ≤ c a) (v : Summable (moment d c))
    (f : D → ℝ) (l : ∀ i : D, |f i| ≤ field D d c i) :
    √(∑ i, (f i)^2) ≤ (∑' a, moment d c a) * √(perimeter D) := by
  have w := Real.sqrt_le_sqrt (norm u v f l)
  have z : 0 ≤ ∑' a, moment d c a :=
    tsum_nonneg fun i => mul_nonneg (HalfMoment.nonneg _) (u i)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq z] at w
  exact w

variable {γ : Type*} {e : γ → Site} {k : γ → ℝ}

theorem comparison (H : Ω → ℝ) (a : D → ℝ) (X : D → Ω → ℝ)
    (u : ∀ i, 0 ≤ c i) (v : Summable (moment d c))
    (p : ∀ i, 0 ≤ k i) (q : Summable (moment e k))
    (external : ∀ i : D, |a i| ≤ field D d c i)
    (pinned : ∀ i : D, |mean H (X i)| ≤ field D e k i)
    {R : ℝ} (r : 0 ≤ R)
    (mix : ∀ t ∈ Set.Ioo (0:ℝ) 1, rows (tilt H (pairing a X) t) X R) :
    |logSum (tilt H (pairing a X) 1) - logSum H| ≤
      ((∑' i, moment d c i) * (∑' i, moment e k i) +
        R * (∑' i, moment d c i)^2 / 2) * perimeter D := by
  have z : 0 ≤ ∑' a, moment d c a :=
    tsum_nonneg fun i => mul_nonneg (HalfMoment.nonneg _) (u i)
  refine (change H a X mix).trans ?_
  have s := mul_le_mul (root u v a external) (root p q (fun i => mean H (X i)) pinned)
    (Real.sqrt_nonneg _) (mul_nonneg z (Real.sqrt_nonneg _))
  have t := mul_le_mul_of_nonneg_left (norm u v a external) r
  apply (add_le_add s (div_le_div_of_nonneg_right t (by norm_num : (0:ℝ) ≤ 2))).trans
  have b := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (perimeter D))
  apply le_of_eq
  linear_combination (∑' i, moment d c i) * (∑' i, moment e k i) * b

end Dipolar.OuterPressure
