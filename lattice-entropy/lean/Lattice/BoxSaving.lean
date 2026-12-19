module

public import Lattice.BoxEnergy

/-!
# A common power saving for commutators of the thermal generator
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
open Lattice.WaveAverage (int)
open Lattice.WaveMoments (mass size first second Mixed)
open Lattice.LevelCooling (tail tail_range)
open Lattice.FlowLogistic (p)
open Lattice.WaveThermal (Modulus step Profile)
open Lattice.WaveCone (Transverse near)
open scoped ContDiff
open Lattice.WaveDisjoint (residual envelope penalty)
open Lattice.WavePacket (On poly)
open scoped Pointwise
open Lattice.BoxSeries (block multiplier)
open Lattice.BoxSmooth (smooth wave cover)
open Lattice.PropagationSmooth (cube)
open Continuum.WavePrice (logWeight)
open Continuum.RealResolvent (price)
open Continuum.SquareFTC (unit)
open Lattice.TiltInputs (tag Separator Smoothed)
open Lattice.TiltProfile (Level logProfile)
open Lattice.WaveData (Cut Approx)
open Lattice.BoxProfiles (field)
open Lattice.BoxScreen (Gap screen width)
open Lattice.BoxQuiet (Stable Same)
open Lattice.BoxApprox (constant Rates make)
open Lattice.WaveData (scale)
open Lattice.WaveEdge (rowCost)
open Lattice.BoxMetrics (Summary)
open Lattice.BoxScale (Sizes)
open Lattice.BoxEnergy (Cold)
open Lattice.WaveData (toll motion)
namespace Lattice.BoxSaving

universe v
variable {d : Type v} [Fintype d] {F G : UnitAddTorus d → ℂ}
    {r H R Q x T τ ρ a K : ℝ}

def target (d : Type v) [Fintype d] (r x a : ℝ) := r^Fintype.card d / r / x^2 * a^4

def coefficient (d : Type v) [Fintype d] (K ρ : ℝ) :=
  (BoxEnergy.rate ρ * K * constant d)^2 * constant d

theorem count (s : Sizes (Fintype.card d) r H R Q x) :
    R^Fintype.card d = (r^Fintype.card d * Q)/x^4 := by
  have := (BoxScale.bounds s).1
  rw [s.radius,mul_pow,s.count]
  field_simp

theorem mass_bound (s : Sizes (Fintype.card d) r H R Q x) (f : Rates F R H a) :
    mass F ≤ constant d * (r^Fintype.card d * Q/x^4) * a^2 := by
  rw [← count s]; exact f.l2

theorem second_bound (s : Sizes (Fintype.card d) r H R Q x) (f : Rates F R H a) :
    second F ≤ constant d * r^Fintype.card d * Q * a^2 / r^2 := by
  obtain ⟨p,q,h,_⟩ := BoxScale.bounds s
  have c := zero_le_one.trans (BoxApprox.large d)
  have v := f.diff
  rw [count s] at v
  refine v.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (r/x^2)^2)
    (pow_le_pow_left₀ (by positivity) s.lower 2)).trans_eq ?_)
  field_simp

theorem first_bound (s : Sizes (Fintype.card d) r H R Q x) (ha : 0 ≤ a)
    (h : first G ≤ constant d * R^Fintype.card d * a/H^Fintype.card d/H) :
    first G ≤ constant d * Q^2 * a / r := by
  obtain ⟨p,q,l,u,v⟩ := BoxScale.bounds s
  have c := zero_le_one.trans (BoxApprox.large d)
  have z : 1 ≤ x^6 := one_le_pow₀ s.base
  refine h.trans ?_
  calc
    _ ≤ constant d * R^Fintype.card d * a/(r/x^2)^Fintype.card d/(r/x^2) := by
      gcongr <;> exact s.lower
    _ = (constant d * Q^2 * a / r) / x^6 := by
      rw [s.radius,mul_pow,div_pow,s.count]
      field_simp
    _ ≤ _ := div_le_self (by positivity) z

theorem save (s : Sizes (Fintype.card d) r H R Q x) (b : Cold T τ ρ r Q x)
    (hk : 0 ≤ K) (ha : 0 ≤ a) (f : Rates F R H a)
    (h : first G ≤ constant d * R^Fintype.card d * a/H^Fintype.card d/H) :
    toll T τ K F G ≤ coefficient d K ρ * target d r x a := by
  obtain ⟨p,q,l,_,_⟩ := BoxScale.bounds s
  have c := zero_le_one.trans (BoxApprox.large d)
  have v := b.reg
  have u := b.pos
  have w := BoxEnergy.positive s b
  have t : 0 ≤ first G := integral_nonneg fun _ => by positivity
  have g : 0 ≤ second F := integral_nonneg fun _ => sq_nonneg _
  have y : 0 ≤ WavePhase.slope T τ := by unfold WavePhase.slope; positivity
  have n : 0 ≤ BoxEnergy.rate ρ := by unfold BoxEnergy.rate; positivity
  have j : 0 ≤ coefficient d K ρ := mul_nonneg (sq_nonneg _) c
  unfold toll
  calc
    _ ≤ (BoxEnergy.rate ρ*r*Q^5 * K * (constant d * Q^2 * a/r))^2 *
        (constant d * r^Fintype.card d * Q * a^2 / r^2) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_right (BoxEnergy.slope s b) hk)
          (first_bound s ha h) t (by positivity)) 2) (second_bound s f) g (sq_nonneg _)
    _ = coefficient d K ρ * (r^Fintype.card d / r * a^4) * (Q^15/r) := by
      unfold coefficient;field_simp
    _ ≤ coefficient d K ρ * (r^Fintype.card d / r * a^4) * (1/x^2) :=
      mul_le_mul_of_nonneg_left (BoxEnergy.cost_comparison s) (by positivity)
    _ = _ := by unfold target;ring

#print axioms save

end Lattice.BoxSaving
