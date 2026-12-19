module

public import Lattice.ShiftTraceMean
public import Lattice.SiteChange
public import Lattice.InsertionBound

/-!
# Uniform entropy spread and continuity under perturbing insertion costs

The boundary tube controls the number of changed sites uniformly in both
shifts. This converts bounds on single-site insertions into area-normalized
bounds for the entire sample and its shift mean.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms Lattice.Symbol
open Continuum.Renyi (entropy)
namespace Lattice.ShiftTrace

variable {d : Type*} [Fintype d]

theorem area_nonnegative {L : ℝ} (p : 1 ≤ L) : 0 ≤ areaInv d L := by
  unfold areaInv
  positivity

/-- A normalized bound on the changed site count gives a normalized bound
on any statistic with prescribed single-site costs. -/
theorem compare_of_cost {G : Type*} [DecidableEq G] {q : Finset G → ℝ}
    {r M C : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (cost : ∀ S x, x ∉ S → |SiteChange.cost q S x| ≤ M)
    (A B : Finset G)
    (change : r * (((A \ B).card : ℝ) + (B \ A).card) ≤ C) :
    |r*(q A-q B)| ≤ C*M := by
  have b := SiteChange.compare (q := q) (F := A ∪ B) (w := fun _ => M)
    (fun x _ S _ hx => cost S x hx) Finset.subset_union_left Finset.subset_union_right
  simp only [Finset.sum_const,nsmul_eq_mul] at b
  rw [abs_mul,abs_of_nonneg hr]
  calc
    _ ≤ r*(((A \ B).card : ℝ)*M + ((B \ A).card : ℝ)*M) :=
      mul_le_mul_of_nonneg_left b hr
    _ = (r*(((A \ B).card : ℝ) + (B \ A).card))*M := by ring
    _ ≤ C*M := mul_le_mul_of_nonneg_right change hM

/-- Both shifts may be arbitrary points of the unit cell. The constant
depends on the region through a boundary-tube bound. -/
theorem normalized_changes (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      areaInv d L *
        (((sites bnd L θ \ sites bnd L φ).card : ℝ) +
          (sites bnd L φ \ sites bnd L θ).card) ≤ C := by
  obtain ⟨R,rad⟩ := (Atoms.bounded bnd).exists_norm_le
  obtain ⟨K,thin⟩ := Continuum.GraphTube.thin (Atoms.bounded bnd) smooth
    (R+TubeCounting.cellDiameter d)
  refine ⟨2*TubeCounting.cellDiameter d*K,
    mul_nonneg (mul_nonneg (by norm_num) TubeCounting.cellDiameter_pos.le) thin.1,?_⟩
  intro L p θ hθ φ hφ
  have h := TubeCounting.changes D R rad p (sites bnd L θ) (sites bnd L φ)
    θ φ hθ hφ (sampled bnd L θ hθ) (sampled bnd L φ hφ)
  exact (mul_le_mul_of_nonneg_left h (area_nonnegative p)).trans
    (TubeCounting.normalized_tube_bound D thin p)

/-- A region-dependent constant controls the spread of every finite-sample
statistic whose insertion costs are bounded. -/
theorem uniform (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (q : Finset (d → ℤ) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ S x, x ∉ S → |SiteChange.cost q S x| ≤ M) →
      ∀ θ ∈ unitCell,
        (∀ φ ∈ unitCell,
          |areaInv d L*(q (sites bnd L θ)-q (sites bnd L φ))| ≤ C*M) ∧
        |areaInv d L*(q (sites bnd L θ)-mean q (sites bnd L))| ≤ C*M := by
  obtain ⟨C,hC,changes⟩ := normalized_changes D bnd smooth
  refine ⟨C,hC,?_⟩
  intro L p q M hM h θ hθ
  have pair (φ : d → ℝ) (hφ : φ ∈ unitCell) :
      |areaInv d L*(q (sites bnd L θ)-q (sites bnd L φ))| ≤ C*M :=
    compare_of_cost (area_nonnegative p) hM h _ _ (changes L p θ hθ φ hφ)
  exact ⟨pair,against_mean q (sites bnd L) (sites_integrable op bnd (zero_lt_one.trans_le p) q)
    θ (areaInv d L) (C*M) pair⟩

/-- Uniform area-normalized entropy spread for every measurable occupation
between zero and one and every positive Rényi order. -/
theorem entropy_uniform (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : UnitAddTorus d → ℝ) (ha : Occupation a) (α : ℝ), 0 < α →
      ∀ (L : ℝ), 1 ≤ L → ∀ θ ∈ unitCell,
        (∀ φ ∈ unitCell,
          |areaInv d L*(SiteTrace.excess ha (entropy α) (sites bnd L θ) -
            SiteTrace.excess ha (entropy α) (sites bnd L φ))| ≤ C) ∧
        |areaInv d L*(SiteTrace.excess ha (entropy α) (sites bnd L θ) -
          mean (SiteTrace.excess ha (entropy α)) (sites bnd L))| ≤ C := by
  obtain ⟨C,hC,H⟩ := uniform D op bnd smooth
  have M : 0 ≤ 2*Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨C*(2*Real.log 2),mul_nonneg hC M,?_⟩
  intro a ha α p L size θ hθ
  exact H L size (SiteTrace.excess ha (entropy α)) (2*Real.log 2) M
    (fun S x hx => InsertionBound.entropy_excess_insert_all ha p S x hx) θ hθ

/-- The same spread bound applies to the entropy trace before subtracting
the thermal bulk term. -/
theorem entropy_trace_uniform (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : UnitAddTorus d → ℝ) (ha : Occupation a) (α : ℝ), 0 < α →
      ∀ (L : ℝ), 1 ≤ L → ∀ θ ∈ unitCell,
        (∀ φ ∈ unitCell,
          |areaInv d L*(SiteTrace.trace ha (entropy α) (sites bnd L θ) -
            SiteTrace.trace ha (entropy α) (sites bnd L φ))| ≤ C) ∧
        |areaInv d L*(SiteTrace.trace ha (entropy α) (sites bnd L θ) -
          mean (SiteTrace.trace ha (entropy α)) (sites bnd L))| ≤ C := by
  obtain ⟨C,hC,H⟩ := uniform D op bnd smooth
  have M : 0 ≤ 2*Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨C*(2*Real.log 2),mul_nonneg hC M,?_⟩
  intro a ha α p L size θ hθ
  exact H L size (SiteTrace.trace ha (entropy α)) (2*Real.log 2) M
    (fun S x hx => InsertionBound.entropy_trace_insert ha p S x hx) θ hθ

end Lattice.ShiftTrace
