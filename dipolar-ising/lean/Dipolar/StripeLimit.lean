module

public import Dipolar.UniformDeletion
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Local convergence without a subsequence

A weak cluster point gives the Gibbs property and purity. The
uniform deletion estimate then identifies every local expectation
in every translated sequence of boxes. In particular the pair
readings are periodic, which need not follow from periodicity
of the one-point function alone.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.CellHamiltonian Dipolar.ThermalInput
open Dipolar.SpinProbe Dipolar.CenteredSquares Dipolar.ExpandingSquares
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Mixing
open Thermal.KernelMixing Thermal.SpatialCharge
open scoped Classical
open Dipolar.UniformDeletion Thermal.PairReading
namespace Dipolar.StripeLimit

variable {O : OrbitPair} {β w : ℝ} {c : O.Setup} {q : O.Label}
variable {μ : Law Plane} {H M : Site → Site → ℝ} {a b : ℝ} {T : Finset Plane} {g : Test Plane}

def Selected (c : O.Setup) (β w : ℝ) (q : O.Label) (μ : Law Plane) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (sequence c β w q 0 ∘ φ) atTop (𝓝 μ)

theorem select (c : O.Setup) (β w : ℝ) (q : O.Label) :
    ∃ μ : Law Plane, Selected c β w q μ :=
  CompactSpace.tendsto_subseq (sequence c β w q 0)

theorem phase (s : Selected c β w q μ) (u : Good c β w) :
    Phase.Ordered (O.R.potential (O.current β w)) β (SpinTable.state q.val)
      (SpinRates.error c β) (Crossing.Related (SpinTable.state q.val)) μ := by
  obtain ⟨v,b,z,r⟩ := u
  obtain ⟨φ,m,l⟩ := s
  exact Phase.ordered_limit (WeakLimit.inversePower_affine O.R.dim)
    (tendsto_const_nhds (x := O.current β w))
    (fun i => (limits (v := v) b r q 0 i).mono fun _ h => h.1)
    (estimates (v := v) b r q 0) m l

theorem approx (c : O.Setup) (p : Feedback.Small H M a b) (hg : LocalOn T g)
    (o : Plane) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ R in atTop, ∀ {β w : ℝ} {q : O.Label} {μ : Law Plane},
      Dominates c β H M → Good c β w → Selected c β w q μ →
      |means μ g - means (sequence c β w q o R) g| ≤ ε := by
  obtain ⟨A,f⟩ := far (c := c) p hg pos
  filter_upwards [covers o A] with R d
  intro β w q μ e u s
  obtain ⟨φ,m,l⟩ := s
  have t : Tendsto (fun N => means (sequence c β w q 0 (φ N)) g) atTop (𝓝 (means μ g)) :=
    ((Specification.continuous_mean g.continuous).tendsto μ).comp l
  refine le_of_tendsto (t.sub_const _).abs ?_
  filter_upwards [m.tendsto_atTop.eventually (covers 0 (region o R))] with N r
  exact f e u q o R _ d r

theorem local_limit (s : Selected c β w q μ) (u : Good c β w) (hg : LocalOn T g) (o : Plane) :
    Tendsto (fun N => means (sequence c β w q o N) g) atTop (𝓝 (means μ g)) := by
  obtain ⟨v,b,z,r⟩ := u
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [approx c (CellMixing.resolves b) hg o (half_pos pos)] with N L
  rw [dist_comm,Real.dist_eq]
  exact (L ⟨le_rfl,le_rfl⟩ ⟨v,b,z,r⟩ s).trans_lt (half_lt_self pos)

theorem transformed (u : Good c β w) {e : Plane ≃ Plane}
    (a : CenteredSquares.Isometry e) (b : ∀ i, SpinTable.state q.val (e i) = SpinTable.state q.val i)
    (N : ℕ) (i j : Plane) :
    means (sequence c β w q (e 0) N) (test (e i) (e j)) =
      means (sequence c β w q 0 N) (test i j) := by
  obtain ⟨v,_⟩ := u
  have g := BinaryEnergy.physical_energy c v w
  have d := (congrArg Nat.succ (SquareLaws.area 0 N)).le
  have h := (congrArg Nat.succ (SquareLaws.area (e 0) N)).le
  have y := SquareLaws.integral a b g d h (fun _ => 1)
  simp only [mul_one] at y
  unfold ExpandingSquares.sequence
  rw [SquareLaws.mean,SquareLaws.mean,CellExpectation.average,CellExpectation.average,
    Cavity.mass,Cavity.mass,y,SquareLaws.integral a b g d h]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have z : test (e i) (e j) (move e x) = test i j x := by
    change Cuts.pair (move e x) (e i) (e j) = Cuts.pair x i j
    simp only [Cuts.pair,Cuts.sign,move,e.symm_apply_apply]
  rw [z]

theorem periodic (s : Selected c β w q μ) (u : Good c β w) {K : ℕ}
    (p : Periodic.Repeats K (SpinTable.state q.val)) : invariant μ K := by
  intro i j k
  let e := Equiv.addRight (K • k)
  have a : CenteredSquares.Isometry e := fun x y => by
    change Grid.rad (x+K • k-(y+K • k)) = Grid.rad (x-y)
    rw [add_sub_add_right_eq_sub]
  have m := local_limit s u (reads (e i) (e j)) (e 0)
  exact tendsto_nhds_unique (m.congr (fun N =>
    transformed u a (fun x => p x k) N i j)) (local_limit s u (reads i j) 0)

end Dipolar.StripeLimit
