module

public import Lattice.BoxResidual

/-!
# Boundary, thermal and resonance estimates at a common scale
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
open Lattice.BoxSaving (target)
open Lattice.TiltInputs (Estimate)
open Lattice.WaveData (Bounds)
namespace Lattice.BoxCharge

universe v
variable {d : Type v} [Fintype d] {F G : UnitAddTorus d → ℂ}
    {r H R Q x T τ ρ a K : ℝ}
variable {L U M : ℝ}

def area (d : Type v) [Fintype d] (r : ℝ) := r^Fintype.card d/r

structure Cap (d : Type v) [Fintype d] (K ρ U M : ℝ) : Prop where
  pos : 1 ≤ M
  base : 2*constant d*scale K ≤ M^2
  near : 2*U*constant d^2*scale K ≤ M^2/4
  far : constant d^3*scale K ≤ M^2/4
  commute : BoxSaving.coefficient d K ρ ≤ M^2
  packing : BoxResidual.cost d K ρ ≤ M^2

theorem exists_cap (d : Type v) [Fintype d] (K ρ U : ℝ) : ∃ M, Cap d K ρ U M := by
  have f : Set.Finite ({1,2*constant d*scale K,8*U*constant d^2*scale K,
      4*constant d^3*scale K,BoxSaving.coefficient d K ρ,BoxResidual.cost d K ρ} : Set ℝ) :=
    by simp
  obtain ⟨M,t⟩ := f.bddAbove
  simp only [upperBounds, mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,
    forall_eq_or_imp,forall_eq] at t
  refine ⟨M,t.1,?_,?_,?_,?_,?_⟩
  all_goals linarith [sq_nonneg (M-1)]

theorem target_pos (d : Type v) [Fintype d] (h : 0 < r) (x a : ℝ) :
    0 ≤ target d r x a := by unfold target;positivity

theorem weak (c : Cap d K ρ U M) (k : 1 ≤ K) (h : 0 < r) (f : Rates F r r 1) :
    scale K * (mass F/r+r*second F) ≤ M^2 * area d r := by
  have l : 0 ≤ scale K := by unfold scale;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c.base (show 0 ≤ area d r by unfold area;positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right f.l2 h.le) (mul_le_mul_of_nonneg_left f.diff h.le)) l) ?_
  apply le_of_eq
  unfold area
  field_simp;ring

theorem hot (c : Cap d K ρ U M) (k : 1 ≤ K) (h : 0 < r)
    (p : 0 < x) (u : 1 ≤ a) (w : x^2/r ≤ T) (f : Rates F r r 1) :
    scale K/T * second F ≤ M^2 * target d r x a := by
  have l : 0 ≤ scale K := by unfold scale;positivity
  have cp := zero_le_one.trans (BoxApprox.large d)
  have t : 0 < x^2/r := by positivity
  have j : 0 ≤ second F := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ scale K/(x^2/r) * (constant d*r^Fintype.card d*1^2/r^2) :=
      mul_le_mul (div_le_div_of_nonneg_left l t w) f.diff j (by positivity)
    _ = (constant d*scale K) * (area d r / x^2) := by unfold area;field_simp
    _ ≤ _ := mul_le_mul (by linarith [c.base,mul_nonneg cp l]) (le_mul_of_one_le_right
      (by unfold area; positivity) (one_le_pow₀ u)) (by unfold area; positivity) (sq_nonneg _)

theorem near (s : Sizes (Fintype.card d) r H R Q x) (c : Cap d K ρ U M)
    (k : 1 ≤ K) (o : 0 ≤ U) (p : 1 ≤ a) (f : Rates F r r 1)
    (z : 0 ≤ L) (e : L ≤ U*H*area d r) :
    L*rowCost (scale K) F ≤ M^2/4*target d r x a := by
  obtain ⟨xp,_,rp,hp,_⟩ := BoxScale.bounds s
  have r' := zero_lt_one.trans_le rp
  have j := zero_le_one.trans (BoxApprox.large d)
  have l : 0 ≤ scale K := by unfold scale; positivity
  have y : 0 ≤ area d r := by unfold area; positivity
  have u := e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.upper o) y)
  calc
    _ ≤ U*(2*r/x^2)*area d r * (constant d^2*scale K/r) :=
      (mul_le_mul_of_nonneg_left (BoxMetrics.edge_bound r' f l) z).trans
        (mul_le_mul_of_nonneg_right u (by positivity))
    _ = (2*U*constant d^2*scale K)*(area d r/x^2) := by field_simp
    _ ≤ _ := mul_le_mul c.near (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ p)) (by positivity) (by positivity)

theorem far (s : Sizes (Fintype.card d) r H R Q x) (c : Cap d K ρ U M)
    (k : 1 ≤ K) (p : 1 ≤ a) (f : Rates F R R 1)
    (z : 0 ≤ L) (e : L ≤ constant d*r^Fintype.card d) :
    L*rowCost (scale K) F ≤ M^2/4*target d r x a := by
  obtain ⟨xp,_,rp,_,pp⟩ := BoxScale.bounds s
  have l : 0 ≤ scale K := by unfold scale; positivity
  have y : 0 ≤ area d r := by unfold area; positivity
  calc
    _ ≤ constant d*r^Fintype.card d * (constant d^2*scale K/R) :=
      (mul_le_mul_of_nonneg_left (BoxMetrics.edge_bound pp f l) z).trans
        (mul_le_mul_of_nonneg_right e (by positivity))
    _ = (constant d^3*scale K)*(area d r/x^2) := by rw [s.radius,area];ring
    _ ≤ _ := mul_le_mul c.far (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ p)) (by positivity) (by positivity)

#print axioms exists_cap

end Lattice.BoxCharge
