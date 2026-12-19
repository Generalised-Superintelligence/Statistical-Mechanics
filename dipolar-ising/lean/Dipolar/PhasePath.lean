module

public import Dipolar.SmoothCrossing
public import Thermal.CylinderLimit

/-!
# Weakly continuous pure phases and their spatial symmetries

The square limit is independent of the center and of the subsequence.
For any isometry fixing the reference, the entire limiting law retains
the symmetry. The path converges weakly to the frozen stripe as the
temperature tends to zero.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.CellHamiltonian Dipolar.ThermalInput
open Dipolar.SpinProbe Dipolar.CenteredSquares Dipolar.ExpandingSquares
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Mixing
open Thermal.KernelMixing Thermal.SpatialCharge
open scoped Classical
open Dipolar.UniformDeletion Dipolar.StripeLimit Dipolar.ThermalArc
open Thermal.CylinderLimit Thermal.TwinSlopes Set
namespace Dipolar.PhasePath

variable {O : OrbitPair} {β w : ℝ} {c : O.Setup} {q : O.Label}
variable {μ : Law Plane}

theorem full (s : Selected c β w q μ) (u : Good c β w) (o : Plane) :
    Tendsto (sequence c β w q o) atTop (𝓝 μ) :=
  weak fun _ _ h => local_limit s u h o

theorem unique (s : Selected c β w q μ) (u : Good c β w)
    {ν : Law Plane} (r : Selected c β w q ν) : μ = ν := by
  obtain ⟨φ,m,l⟩ := r
  exact tendsto_nhds_unique ((full s u 0).comp m.tendsto_atTop) l

def moved (e : Plane ≃ Plane) (g : Test Plane) : Test Plane :=
  ⟨fun x => g (move e x),g.continuous.comp (continuous_pi fun i => continuous_apply (e.symm i))⟩

def symmetric (x : State) (μ : Law Plane) :=
  ∀ e : Plane ≃ Plane, CenteredSquares.Isometry e → (∀ i, x (e i) = x i) →
    ∀ g : Test Plane, means μ g = means μ (moved e g)

theorem symmetry (s : Selected c β w q μ) (u : Good c β w) :
    symmetric (SpinTable.state q.val) μ := by
  intro e a b g
  have l := full s u (e 0)
  have r := full s u 0
  obtain ⟨v,_⟩ := u
  have h := BinaryEnergy.physical_energy c v w
  have f (N : ℕ) : means (sequence c β w q (e 0) N) g =
      means (sequence c β w q 0 N) (moved e g) := by
    have d := (congrArg Nat.succ (SquareLaws.area 0 N)).le
    have z := (congrArg Nat.succ (SquareLaws.area (e 0) N)).le
    have y := SquareLaws.integral a b h d z (fun _ => 1)
    simp only [mul_one] at y
    unfold ExpandingSquares.sequence
    rw [SquareLaws.mean,SquareLaws.mean,CellExpectation.average,CellExpectation.average,
      Cavity.mass,Cavity.mass,y,SquareLaws.integral a b h d z]
    rfl
  have k : Tendsto (fun N => means (sequence c β w q (e 0) N) g) atTop (𝓝 (means μ g)) :=
    ((Specification.continuous_mean g.continuous).tendsto μ).comp l
  exact tendsto_nhds_unique (k.congr f)
    (((Specification.continuous_mean (moved e g).continuous).tendsto μ).comp r)

variable {h : ℕ} {t : Bool} {c : Choice h t} {q : Labels h t}
variable {a B : ℝ} {z : ℝ → ℝ} {ρ : Laws} (p : Track c z a B)
variable (s : ∀ x, Selected c x (z x) q (ρ x))
include p s

theorem continuous {x : ℝ} (v : x ∈ Ioi B) : ContinuousAt ρ x := by
  obtain ⟨_,_,k,_⟩ := arc p
  have u : ∀ᶠ y in 𝓝 x, Good c y (z y) ∧ Selected c y (z y) q (ρ y) := by
    filter_upwards [Ioi_mem_nhds (show B < x from v)] with y l
    exact ⟨p.tuned y l,s y⟩
  exact weak fun _ _ g => WindowReading.limit u (p.uniform x v) (exchange_continuous k v) g

theorem zero :
    Tendsto ρ atTop (𝓝 (frozen (SpinTable.state q.val))) := by
  have d : Tendsto (fun x => Real.exp (-(a*x))) atTop (𝓝 0) := by
    have l := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (StripCooling.linear p.decay))
    simpa only [Function.comp_def,mul_comm a] using l
  apply freeze d
  filter_upwards [eventually_gt_atTop B] with x u
  exact fun i => ((StripeLimit.phase (s x) (p.tuned x u)).pin i).trans (p.bound x u)

end Dipolar.PhasePath
