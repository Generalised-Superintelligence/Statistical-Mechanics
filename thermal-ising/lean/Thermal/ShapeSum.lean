module

public import Thermal.SoftChannel
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing the cost of a contour over its fillings

We first combine all decorations of a fixed shape. Only the count
of shapes at a prescribed site is required to grow exponentially
in the support size. The number of decorations can grow exponentially
in the area.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls

namespace Thermal.ShapeSum

variable {I Γ Λ : Type*} [DecidableEq Λ] [DecidableEq I] [Fintype Γ]

def hit (G : Model I Γ) (i : I) := univ.filter fun g => i ∈ G.body g

def group (s : Γ → Λ) (l : Λ) := univ.filter fun g => s g = l

def amount (K δ : ℝ) := (K*δ) * (1-K*δ)⁻¹

def growth (G : Model I Γ) (s : Γ → Λ) (n : Λ → ℕ) (K : ℝ) :=
  ∀ (i : I) (j : ℕ), (((hit G i).image s).filter (fun l => n l = j)).card ≤ K ^ (j+1)

variable {G : Model I Γ} {s : Γ → Λ} {n : Λ → ℕ} {K δ : ℝ}

theorem geo {r : ℝ} (a : 0 ≤ r) (b : r < 1) (S : Finset ℕ) :
    ∑ j ∈ S, r^(j+1) ≤ r*(1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one a b]
  simp_rw [pow_succ']
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one a b).sum_le_tsum _ (fun j _ => pow_nonneg a j)) a

theorem site (p : growth G s n K) (a : 0 ≤ K) (b : 0 ≤ δ) (e : K*δ < 1) (i : I) :
    ∑ l ∈ (hit G i).image s, δ ^ (n l + 1) ≤ amount K δ := by
  let H := (hit G i).image s
  have m : ∀ l ∈ H, n l ∈ H.image n := fun _ h => mem_image_of_mem n h
  rw [← sum_fiberwise_of_maps_to m]
  refine le_trans ?_ (geo (mul_nonneg a b) e (H.image n))
  apply sum_le_sum
  intro j _
  let T := H.filter (fun l => n l = j)
  have r : ∑ l ∈ T, δ ^ (n l + 1) = ∑ _ ∈ T, δ ^ (j+1) :=
    sum_congr rfl fun l h => by rw [(mem_filter.mp h).2]
  rw [r,sum_const,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (p i j) (pow_nonneg b _)

theorem price (p : growth G s n K) (a : 0 ≤ K) (b : 0 ≤ δ) (e : K*δ < 1) (i : I)
    {f : Γ → ℝ} (v : ∀ g, 0 ≤ f g) (w : ∀ l, ∑ g ∈ group s l, f g ≤ δ^(n l+1)) :
    ∑ g ∈ hit G i, f g ≤ amount K δ := by
  have m : ∀ g ∈ hit G i, s g ∈ (hit G i).image s := fun g u => mem_image_of_mem s u
  rw [← sum_fiberwise_of_maps_to m]
  refine le_trans ?_ (site p a b e i)
  apply sum_le_sum
  intro l _
  exact (sum_le_sum_of_subset_of_nonneg
    (show (hit G i).filter (fun g => s g = l) ⊆ group s l from
      fun g t => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2⟩)
    (fun g _ _ => v g)).trans (w l)

theorem weighted (p : growth G s n K) (a : 0 ≤ K) (b : 0 ≤ δ)
    {R : ℝ} (u : 0 ≤ R) (e : K*(R*δ) < 1) (i : I)
    {f z : Γ → ℝ} (v : ∀ g, 0 ≤ f g) (x : ∀ g, 0 ≤ z g)
    (r : ∀ g, z g ≤ R^(n (s g)+1))
    (w : ∀ l, ∑ g ∈ group s l, f g ≤ δ^(n l+1)) :
    ∑ g ∈ hit G i, f g * z g ≤ amount K (R*δ) := by
  refine price p a (mul_nonneg u b) e i (fun g => mul_nonneg (v g) (x g)) ?_
  intro l
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w l) (pow_nonneg u _))
  rw [mul_sum]
  apply sum_le_sum
  intro g d
  have h := r g
  rw [(mem_filter.mp d).2] at h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h (v g)

end Thermal.ShapeSum
