module

public import Lattice.RootAverage

/-!
# An integral formula with a position-dependent insertion order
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
open Lattice.RootAverage
namespace Lattice.RootLimit

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}

omit [CompactSpace X] in
theorem state_borel : BorelSpace (State X d) := by
  let _ : BorelSpace (Pattern d × Pattern d × Pattern d) := inferInstance
  exact Prod.borelSpace

attribute [local instance] state_borel

def Slow (a : ℕ → Frame bnd X) :=
  ∀ h : d → ℤ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ m ∈ (a n).V, m+h ∈ (a n).V →
    dist ((a n).mark m) ((a n).mark (m+h)) < δ

variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem weights (s : Slow a) {f : X → ℝ} (cf : Continuous f)
    {ε : ℝ} (he : 0 < ε) (N : Finset (d → ℤ)) :
    ∀ᶠ n in atTop, RootWeights.SmoothOn (f ∘ (a n).mark) (a n).V N ε := by
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) ε he
  have w : ∀ᶠ n in atTop, ∀ h ∈ N, ∀ m ∈ (a n).V, m+h ∈ (a n).V →
      dist ((a n).mark m) ((a n).mark (m+h)) < δ :=
    (eventually_all_finset _).mpr fun h _ => s h δ hδ
  filter_upwards [w] with n hn
  intro m hm h hh p
  exact (le_abs_self _).trans (by simpa [Real.dist_eq] using (u (hn h hh m hm p)).le)

theorem extract [Nonempty X] (op : IsOpen D)
    (a : ℕ → Frame bnd X) (h : ∀ n, areaInv d (a n).L * (a n).V.card ≤ C) :
    ∃ (ν : FiniteMeasure (State X d)) (p : ℕ → ℕ), StrictMono p ∧
      Tendsto (fun i => mix (a (p i))) atTop (𝓝 ν) := by
  apply RootCompact.extract (C := C.toNNReal) (fun i => mix (a i))
  intro n
  rw [← NNReal.coe_le_coe,RootMix.mass _ op]
  exact (h n).trans (Real.le_coe_toNNReal _)

variable [LinearOrder d] {q : Finset (d → ℤ) → ℝ} (r : Rule q)

theorem localize (op : IsOpen D) (s : Slow a)
    (h : ∀ n, areaInv d (a n).L * (a n).V.card ≤ C)
    (l : Tendsto (fun n => mix (a n)) atTop (𝓝 ν)) (ψ : Height d) :
    Vanishes (ν : Measure (State X d)) Prod.fst
      (fun z => value r (fun _ => ψ) z - value r (fun _ => 0) z) := by
  intro f cf hf
  have lim := (RootCompact.weak l (test_cont r cf ψ)).abs
  apply tiny (C := C*(4+8*r.K))
  intro ε he
  obtain ⟨N,t⟩ := localized (bnd := bnd) (X := X) r op he
  apply le_of_tendsto lim
  filter_upwards [weights s cf he N] with n hn
  refine (t (a n) f cf hf hn ψ).trans ?_
  have := r.k0
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h n) (by positivity)) he.le

theorem formula (op : IsOpen D) (s : Slow a)
    (h : ∀ n, areaInv d (a n).L * (a n).V.card ≤ C)
    (l : Tendsto (fun n => mix (a n)) atTop (𝓝 ν))
    {φ : X → Height d} (m : Measurable (fun x => mask (φ x))) :
    Tendsto (fun n => SamplingFloor.error q bnd (a n).L (a n).θ) atTop
      (𝓝 (∫ z, value r φ z ∂(ν : Measure (State X d)))) := by
  rw [RootSelect.replace r m (localize r op s h l)]
  exact (RootCompact.weak l (continuous_fixed r 0)).congr
    (fun n => discrepancy r (a n) op 0)

#print axioms formula

end Lattice.RootLimit
