module

public import Dipolar.StripeLimit

/-!
# Continuity of local stripe readings in the physical parameters

The exterior stripe fixes a finite set of allowed spin configurations.
Writing the score in physical variables bypasses the auxiliary field
parameters used to find the crossing.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.CellHamiltonian Dipolar.ThermalInput
open Dipolar.SpinProbe Dipolar.CenteredSquares Dipolar.ExpandingSquares
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Mixing
open Thermal.KernelMixing Thermal.SpatialCharge
open scoped Classical
open Dipolar.UniformDeletion Dipolar.StripeLimit Thermal.Specification
namespace Dipolar.WindowReading

variable {O : OrbitPair} {c : O.Setup} {β w : ℝ}

theorem energy_continuous (R : Exponent) (D : Finset Plane) (x : State) :
    Continuous fun J => energy (R.potential J) D x := by
  have p : WeakLimit.Affine R.potential := WeakLimit.inversePower_affine R.dim
  have r (i : Plane) : Continuous fun J => row (R.potential J) i x :=
    (WeakLimit.row_joint p i).comp (continuous_id.prodMk continuous_const)
  have u (i j : Plane) : Continuous fun J => (R.potential J).K i j := by
    simp only [funext (fun J => p J i j)]
    fun_prop
  unfold energy Specification.bond
  exact (continuous_finsetSum _ (fun i _ => r i)).sub
    ((continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      ((u i j).mul continuous_const).mul continuous_const))).div_const _)

def support (c : O.Setup) (q : O.Label) (N : ℕ) :=
  (SpinMotion.table (weights c 0 0) ((2*N+1)^2+1) q (region 0 N)).states

def logWeight (R : Exponent) (x y : State) (N : ℕ) (z : ℝ × ℝ) :=
  -z.1 * (energy (R.potential z.2) (SpinTable.plane (region 0 N)) x -
    energy (R.potential z.2) (SpinTable.plane (region 0 N)) y)

def average (c : O.Setup) (q : O.Label) (N : ℕ) (g : Test Plane) (z : ℝ × ℝ) :=
  (∑ x ∈ support c q N, Real.exp (logWeight O.R x (SpinTable.state q.val) N z)*g x) /
    Cavity.mass (support c q N) (fun x => logWeight O.R x (SpinTable.state q.val) N z)

theorem continuous (c : O.Setup) (q : O.Label) (N : ℕ) (g : Test Plane) :
    Continuous (average c q N g) := by
  have u (x : State) : Continuous fun z => Real.exp (logWeight O.R x (SpinTable.state q.val) N z) :=
    (continuous_fst.neg.mul (((energy_continuous O.R _ _).comp continuous_snd).sub
      ((energy_continuous O.R _ _).comp continuous_snd))).rexp
  have b : (support c q N).Nonempty := CellTable.live ..
  exact (continuous_finsetSum _ (fun x _ => (u x).mul continuous_const)).div
    (continuous_finsetSum _ (fun x _ => u x)) (fun _ => (Cavity.positive _ b).ne')

theorem identify (c : O.Setup) (v : 0 < β) (w : ℝ) (q : O.Label) (N : ℕ) (g : Test Plane) :
    means (sequence c β w q 0 N) g = average c q N g (β,O.current β w) := by
  let P := weights c β w
  let L := SpinMotion.table P ((2*N+1)^2+1) q (region 0 N)
  have d := (congrArg Nat.succ (SquareLaws.area 0 N)).le
  have s : L.states = support c q N := by
    ext x
    unfold L support
    rw [SpinMotion.entry,SpinMotion.entry]
  have a (x : State) (m : x ∈ support c q N) :
      L.score x = logWeight O.R x (SpinTable.state q.val) N (β,O.current β w) :=
    SquareLaws.score (BinaryEnergy.physical_energy c v w) ((SquareLaws.entry d).mp m)
  rw [ExpandingSquares.sequence,SquareLaws.mean,CellExpectation.average,average,Cavity.mass,Cavity.mass,s]
  congr 1
  · exact sum_congr rfl fun x m => congrArg (fun t => Real.exp t * g x) (a x m)
  · exact sum_congr rfl fun x m => congrArg Real.exp (a x m)

variable {z : ℝ → ℝ} {q : O.Label} {μ : ℝ → Law Plane}

theorem varies (v : 0 < β)
    (u : ContinuousAt (fun y => O.current y (z y)) β) (c : O.Setup)
    (q : O.Label) (N : ℕ) (g : Test Plane) :
    ContinuousAt (fun y => means (sequence c y (z y) q 0 N) g) β := by
  have e := (continuous c q N g).continuousAt.comp (continuousAt_id.prodMk_nhds u)
  apply e.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds v] with y a
  exact identify c a _ q N g

theorem limit {T : Finset Plane} {g : Test Plane}
    (s : ∀ᶠ y in 𝓝 β, Good c y (z y) ∧ Selected c y (z y) q (μ y))
    (m : UniformCost.common c β) (u : ContinuousAt (fun y => O.current y (z y)) β)
    (hg : LocalOn T g) : ContinuousAt (fun y => means (μ y) g) β := by
  obtain ⟨H,M,a,b,p,e⟩ := m
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨R,r⟩ := (approx c p hg 0 (show 0 < ε/4 by positivity)).exists
  have v : 0 < β := (s.self_of_nhds).1.choose
  have l := Metric.tendsto_nhds.mp (varies v u c q R g) (ε/4) (by positivity)
  filter_upwards [s,e,l] with y f k j
  have m := r k f.1 f.2
  have n := r e.self_of_nhds s.self_of_nhds.1 s.self_of_nhds.2
  rw [Real.dist_eq] at j ⊢
  rw [abs_sub_comm] at n
  calc
    _ ≤ |means (μ y) g - means (sequence c y (z y) q 0 R) g| +
        |means (sequence c y (z y) q 0 R) g - means (μ β) g| := abs_sub_le _ _ _
    _ ≤ ε/4 + (ε/4 + ε/4) := add_le_add m
      ((abs_sub_le _ _ _).trans (add_le_add j.le n))
    _ < ε := by linarith only [pos]

end Dipolar.WindowReading
