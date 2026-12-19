module

public import Lattice.RootMix

/-!
# Discrepancy as the integral of a local charge
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
namespace Lattice.RootAverage

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable [LinearOrder d] {q : Finset (d → ℤ) → ℝ} (r : Rule q)
variable (b : Frame bnd X)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem at_root {u : d → ℝ} (hu : u ∈ unitCell) (m : d → ℤ) (φ : Height d) :
    value r (fun _ => φ) (atom b m u) =
      score r φ (sites bnd b.L b.θ) b.V b.V m -
      score r φ (sites bnd b.L u) b.V b.V m := by
  simp only [value,delta,mask,atom,ref_on bnd _ _ hu,match_order,score]

theorem discrepancy (op : IsOpen D) (φ : Height d) :
    (∫ z, value r (fun _ => φ) z ∂(mix b : Measure (State X d))) =
      SamplingFloor.error q bnd b.L b.θ := by
  rw [integrate b op (continuous_fixed r φ),SamplingFloor.error]
  apply congrArg (areaInv d b.L * ·)
  have i : Integrable (fun u => q (sites bnd b.L u)) (law d) :=
    sites_integrable op bnd (zero_lt_one.trans_le b.large) q
  have h : (∫ u, q (sites bnd b.L b.θ) - q (sites bnd b.L u) ∂law d) =
      q (sites bnd b.L b.θ) - ShiftTrace.mean q (sites bnd b.L) := by
    rw [integral_sub (integrable_const _) i,law,cell_const]
    rfl
  rw [← h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem cell_measurable] with u hu
  simp only [at_root r b hu]
  exact difference r φ (SamplingFloor.changes_on b.exactV b.cell hu)

def test (f : X → ℝ) (φ : Height d) (z : State X d) :=
  f z.1 * (value r (fun _ => φ) z - value r (fun _ => 0) z)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem test_cont {f : X → ℝ} (cf : Continuous f) (φ : Height d) :
    Continuous (test r f φ) := (cf.comp continuous_fst).mul
      ((continuous_fixed r φ).sub (continuous_fixed r 0))

theorem localized (op : IsOpen D) {ε : ℝ} (he : 0 < ε) :
    ∃ N : Finset (d → ℤ), ∀ (a : Frame bnd X) (f : X → ℝ),
      Continuous f → (∀ x, f x ∈ Icc (0:ℝ) 1) →
      RootWeights.SmoothOn (f ∘ a.mark) a.V N ε → ∀ φ : Height d,
      |∫ z, test r f φ z ∂(mix a : Measure (State X d))| ≤
        areaInv d a.L * a.V.card * (4+8*r.K)*ε := by
  obtain ⟨N,h⟩ := RootWeights.weighted r he
  refine ⟨N,?_⟩
  intro a f cf hf smooth φ
  let y := fun (A : Finset (d → ℤ)) (m : d → ℤ) =>
    f (a.mark m) * (score r φ A a.V a.V m - score r 0 A a.V a.V m)
  have s (A) : |∑ m ∈ a.V, y A m| ≤ a.V.card * (2*ε+ε*(4*r.K)) :=
    h a.V (f ∘ a.mark) (fun m _ => hf _) smooth A φ 0
  have bound : |∫ u, ∑ m ∈ a.V, test r f φ (atom a m u) ∂law d| ≤
      a.V.card * (4+8*r.K)*ε := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := a.V.card * (4+8*r.K)*ε) ?_).trans
      (by simp)
    filter_upwards [ae_restrict_mem cell_measurable] with u hu
    have id (m : d → ℤ) : test r f φ (atom a m u) =
        y (sites bnd a.L a.θ) m - y (sites bnd a.L u) m := by
      rw [test,at_root r a hu,at_root r a hu]
      simp only [atom,y]
      ring
    rw [Real.norm_eq_abs,Finset.sum_congr rfl (fun m _ => id m),Finset.sum_sub_distrib]
    refine (abs_sub _ _).trans ?_
    linarith only [s (sites bnd a.L a.θ),s (sites bnd a.L u)]
  rw [integrate a op (test_cont r cf φ),abs_mul,abs_of_nonneg
    (ShiftTrace.area_nonnegative a.large)]
  refine (mul_le_mul_of_nonneg_left bound (ShiftTrace.area_nonnegative a.large)).trans ?_
  exact le_of_eq (by ring)

#print axioms discrepancy
#print axioms localized

end Lattice.RootAverage
