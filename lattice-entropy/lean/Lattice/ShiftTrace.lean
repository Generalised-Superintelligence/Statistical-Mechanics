module

public import Lattice.ShiftTraceBounds

/-!
# Stability of the normalized displacement discrepancy

Uniformly small changes of the insertion costs imply a small change of
the normalized discrepancy, even when the box scale and selected shift
both vary. There is no relation required between the perturbation rate
and the scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
namespace Lattice.ShiftTrace

variable {d : Type*} [Fintype d]

/-- Transfer a uniform perturbation bound for insertion costs to the
bulk-normalized discrepancy between a sample and its shift mean. -/
theorem continuity_of_cost (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (q : ℕ → Finset (d → ℤ) → ℝ) (q₀ : Finset (d → ℤ) → ℝ)
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (S : Finset (d → ℤ)) (x : d → ℤ),
      x ∉ S → |SiteChange.cost (q n) S x - SiteChange.cost q₀ S x| ≤ ε) :
    Tendsto (fun n => areaInv d (L n) *
      ((q n (sites bnd (L n) (θ n)) - mean (q n) (sites bnd (L n))) -
        (q₀ (sites bnd (L n) (θ n)) - mean q₀ (sites bnd (L n))))) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := uniform D op bnd smooth
  rw [Metric.tendsto_nhds]
  intro ε p
  let δ := ε/(C+1)
  have δpos : 0 < δ := div_pos p (by linarith)
  filter_upwards [lim δ δpos] with n hn
  let diff := fun S : Finset (d → ℤ) => q n S-q₀ S
  have insertion (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
      |SiteChange.cost diff S x| ≤ δ := by
    have e : SiteChange.cost diff S x = SiteChange.cost (q n) S x - SiteChange.cost q₀ S x := by
      unfold SiteChange.cost diff
      ring
    rw [e]
    exact hn S x hx
  have b := (H (L n) (size n) diff δ δpos.le insertion (θ n) (ht n)).2
  have hmean : mean diff (sites bnd (L n)) =
      mean (q n) (sites bnd (L n)) - mean q₀ (sites bnd (L n)) :=
    mean_sub (q n) q₀ _ (sites_integrable op bnd (zero_lt_one.trans_le (size n)) (q n))
      (sites_integrable op bnd (zero_lt_one.trans_le (size n)) q₀)
  have e : (q n (sites bnd (L n) (θ n)) - mean (q n) (sites bnd (L n))) -
      (q₀ (sites bnd (L n) (θ n)) - mean q₀ (sites bnd (L n))) =
        diff (sites bnd (L n) (θ n)) - mean diff (sites bnd (L n)) := by
    rw [hmean]
    unfold diff
    ring
  rw [Real.dist_eq,sub_zero,e]
  refine b.trans_lt ?_
  dsimp [δ]
  rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]
  nlinarith only [p]

#print axioms normalized_changes
#print axioms uniform
#print axioms entropy_uniform
#print axioms entropy_trace_uniform
#print axioms continuity_of_cost

end Lattice.ShiftTrace
