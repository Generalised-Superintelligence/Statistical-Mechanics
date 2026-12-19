module
public import Lattice.PatternLossVariation
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open Lattice.Pattern Lattice.Crystal
namespace Lattice.PatternLoss

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem contrast_lower (W A : Finset G) (y : G) (k : ℕ) (hk : 1 ≤ k) :
    2*(W.card : ℝ)*(crossings A (k • y) : ℝ)/(k : ℝ) -
        4*(∑ e ∈ W, (crossings A e : ℝ))/(k : ℝ) ≤
      ∑' m, |(contrast W A y m : ℝ)| := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have h1 := variation_comparison (summable_pool W A)
    ((summable_hit A).mul_left (W.card : ℝ)) (k • y)
  rw [hit_scaled_variation] at h1
  have h2 := variation_nsmul (summable_pool W A) y k
  have h3 := pool_error W A
  have h4 := h1.trans (add_le_add h2 (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)))
  rw [← contrast_variation, ← sub_div, div_le_iff₀ hkp]
  linarith

theorem loss_bound (W A : Finset G) (y : G) (k : ℕ) (hk : 1 ≤ k) :
    (∑' m, loss W A y m) ≤
      2*((W.card : ℝ)*(crossings A y : ℝ) -
        (W.card : ℝ)*(crossings A (k • y) : ℝ)/(k : ℝ) +
        2*(∑ e ∈ W, (crossings A e : ℝ))/(k : ℝ)) := by
  rw [loss_sum]
  refine (sub_le_sub_left (contrast_lower W A y k hk) _).trans (le_of_eq ?_)
  ring

end Lattice.PatternLoss
