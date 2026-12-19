module

public import Lattice.PolyEntropyFloor

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.ShiftTrace Lattice.SiteChange Lattice.SamplingFloor
open Lattice.SamplingPoly (FlatBoundary)

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d]

/-- A single normalized active-set estimate controls every statistic
with a prescribed uniform insertion-cost bound. -/
theorem cost_uniform (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ (q : Finset (d → ℤ) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ S x, x ∉ S → |cost q S x| ≤ M) →
      ∀ θ ∈ unitCell,
        (∀ u ∈ unitCell,
          |areaInv d L * (q (sites bnd L θ)-q (sites bnd L u))| ≤ C*M) ∧
        |error q bnd L θ| ≤ C*M := by
  obtain ⟨C,hC,H⟩ := SamplingPoly.common_exact D bnd flat
  refine ⟨C,hC,?_⟩
  intro L p q M hM h θ hθ
  obtain ⟨V,F,hcount,_,_,samples,v⟩ := H L p
  have pair (u : d → ℝ) (hu : u ∈ unitCell) :
      |areaInv d L * (q (sites bnd L θ)-q (sites bnd L u))| ≤ C*M := by
    have hbound := SiteChange.bound (F := F) (w := fun _ => M)
      (fun x _ S _ hx => h S x hx) (fun _ => hM)
      (samples θ hθ) (samples u hu) (changes_on (bnd := bnd) v hθ hu)
    simp only [Finset.sum_const,nsmul_eq_mul] at hbound
    rw [abs_mul,abs_of_nonneg (area_nonnegative p)]
    exact (mul_le_mul_of_nonneg_left hbound (area_nonnegative p)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcount hM)
  exact ⟨pair,against_mean q (sites bnd L) (sites_integrable op bnd (zero_lt_one.trans_le p) q)
    θ (areaInv d L) (C*M) pair⟩

/-- The area-normalized discrepancy inherits uniform convergence of the
single-site insertion costs, no matter how the scales vary. -/
theorem continuity_of_cost (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D))
    (q : ℕ → Finset (d → ℤ) → ℝ) (q₀ : Finset (d → ℤ) → ℝ)
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (S : Finset (d → ℤ)) (x : d → ℤ),
      x ∉ S → |cost (q n) S x - cost q₀ S x| ≤ ε) :
    Tendsto (fun n => error (q n) bnd (L n) (θ n) - error q₀ bnd (L n) (θ n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := cost_uniform D op bnd flat
  rw [Metric.tendsto_nhds]
  intro ε p
  let δ := ε/(C+1)
  have δpos : 0 < δ := div_pos p (by linarith)
  filter_upwards [lim δ δpos] with n hn
  let diff := fun S : Finset (d → ℤ) => q n S-q₀ S
  have insertion (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
      |cost diff S x| ≤ δ := by
    have e : cost diff S x = cost (q n) S x - cost q₀ S x := by unfold cost diff; ring
    rw [e]
    exact hn S x hx
  have b := (H (L n) (size n) diff δ δpos.le insertion (θ n) (ht n)).2
  have ed : error diff bnd (L n) (θ n) =
      error (q n) bnd (L n) (θ n) - error q₀ bnd (L n) (θ n) :=
    EntropyComparison.error_sub op bnd (zero_lt_one.trans_le (size n)) _ _ _
  rw [Real.dist_eq,sub_zero,← ed]
  refine b.trans_lt ?_
  dsimp [δ]
  rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]
  nlinarith only [p]

#print axioms cost_uniform
#print axioms continuity_of_cost

end Lattice.PolyEntropy
