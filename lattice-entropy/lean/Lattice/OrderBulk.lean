module

public import Lattice.OrderCost
public import Lattice.SiteBoxesTrace

/-!
# The ordered half-space increment is the bulk density
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows Lattice.OrderCost
open Lattice.FejerSymbol (box)
namespace Lattice.OrderBulk

variable {d : Type*} [Fintype d]
variable {q : Finset (d → ℤ) → ℝ}

/-- The same insertion error envelope works for every order. -/
theorem envelope (r : Rule q) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∃ w : (d → ℤ) → ℝ, (∀ i, 0 ≤ w i) ∧
      Controls r.γ (box d n) w ∧
      ∑ i ∈ box d n, w i ≤ (box d n).card * ε := by
  obtain ⟨N,u⟩ := r.modulus (half_pos e)
  have v := (Lattice.SiteBoxes.edge_limit N).mul_const (2*r.K)
  rw [zero_mul] at v
  filter_upwards [v.eventually (gt_mem_nhds (half_pos e))] with n hn
  refine ⟨penalty (box d n) N (ε/2) r.K,
    penalty_nonneg _ _ (half_pos e).le r.k0, u _,?_⟩
  have a : 0 < ((box d n).card:ℝ) := by exact_mod_cast Lattice.SiteBoxes.card_pos n
  change (edge (box d n) N).card / ((box d n).card:ℝ) * (2*r.K) < ε/2 at hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ a] at hn
  rw [penalty_sum]
  linarith

variable [LinearOrder d]

theorem past_pattern (φ : (d → ℤ) →+ ℝ) {B : Finset (d → ℤ)}
    {i t : d → ℤ} (h : i+t ∈ B) :
    t ∈ view i (past (key φ) B i) ↔ t ∈ lower φ := by
  simp only [view,Set.mem_ofPred_eq,past,mem_filter,h,true_and,rooted]

theorem estimate (r : Rule q) (φ : (d → ℤ) →+ ℝ)
    {B : Finset (d → ℤ)} {w : (d → ℤ) → ℝ} (c : Controls r.γ B w) :
    |q B - q ∅ - B.card * r.γ (lower φ)| ≤ ∑ i ∈ B, w i := by
  rw [telescope q (injective φ) B,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [r.finite _ _ (outside _ _ _)]
  exact c i hi _ _ fun _ ht => past_pattern φ ht

/-- The mean increment on large boxes converges to the value on the
full ordered past. The order can refine any real height function. -/
theorem limit (r : Rule q) (φ : (d → ℤ) →+ ℝ) (empty : q ∅ = 0) :
    Tendsto (fun n => q (box d n) / (box d n).card) atTop (𝓝 (r.γ (lower φ))) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [envelope r (half_pos e)] with n hn
  obtain ⟨w,_,h,hw⟩ := hn
  have t := (estimate r φ h).trans hw
  have p : 0 < ((box d n).card:ℝ) := by exact_mod_cast Lattice.SiteBoxes.card_pos n
  rw [empty,sub_zero] at t
  rw [Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact t.trans_lt (by nlinarith)

theorem vacancy {E : Set (UnitAddTorus d)} (m : MeasurableSet E)
    {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (r : Rule (Lattice.SiteTrace.trace (Lattice.Symbol.sea m) f))
    (φ : (d → ℤ) →+ ℝ) : r.γ (lower φ) = 0 := by
  refine tendsto_nhds_unique (limit r φ ?_) (Lattice.SiteBoxes.projection_trace_limit m h h0 h1)
  simp [Lattice.SiteTrace.trace]

#print axioms vacancy

end Lattice.OrderBulk
