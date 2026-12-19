module

public import Lattice.BoxMetrics

/-!
# A common choice of strip width, support radius and translation count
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
namespace Lattice.BoxScale

variable {m : ℕ} {r H R Q x T τ ρ a C K : ℝ}

/-- The ratio x tends slowly to infinity. Q is the number of translates. -/
structure Sizes (m : ℕ) (r H R Q x : ℝ) : Prop where
  base : 1 ≤ x
  count : Q=(x^2)^m*x^4
  room : Q^16 ≤ r
  lower : r/x^2 ≤ H
  upper : H ≤ 2*r/x^2
  radius : R=r*x^2

def degree (m : ℕ) := (2*m+4)*16

def exponent (m : ℕ) := 1/(degree m:ℝ)

theorem positive (m : ℕ) : 0 < exponent m := by unfold exponent degree;positivity

theorem large (s : Sizes m r H R Q x) : x^4 ≤ Q := by
  rw [s.count]
  have p := s.base
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ p))

theorem two (s : Sizes m r H R Q x) : x^2 ≤ Q :=
  (pow_le_pow_right₀ s.base (by decide : 2 ≤ 4)).trans (large s)

theorem one (s : Sizes m r H R Q x) : 1 ≤ Q := (one_le_pow₀ s.base).trans (large s)

theorem cap (s : Sizes m r H R Q x) : Q ≤ r :=
  (le_self_pow₀ (one s) (by decide : (16:ℕ) ≠ 0)).trans s.room

theorem bounds (s : Sizes m r H R Q x) :
    0 < x ∧ 0 < Q ∧ 1 ≤ r ∧ 0 < H ∧ 0 < R := by
  have p := zero_lt_one.trans_le s.base
  have q := one s
  have a := q.trans (cap s)
  exact ⟨p,zero_lt_one.trans_le q,a,(show 0 < r/x^2 by positivity).trans_le s.lower,
    by rw [s.radius];positivity⟩

theorem choose (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ H R Q : ℕ, ∃ x : ℝ, 0 < H ∧ H ≤ r ∧ r ≤ R ∧ 0 < Q ∧
      Sizes m r H R Q x ∧ 1/x ≤ 2 * (r:ℝ)^(-exponent m) := by
  have p : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rp := zero_lt_one.trans_le p
  let y := (r:ℝ)^exponent m
  have y1 : 1 ≤ y := Real.one_le_rpow p (positive m).le
  let n := ⌊y⌋₊
  let x := (n:ℝ)
  let Q := (n^2)^m*n^4
  let R := r*n^2
  have n1 : 1 ≤ n := Nat.le_floor (by simpa using y1)
  have x1 : 1 ≤ x := by unfold x;exact_mod_cast n1
  have xp := zero_lt_one.trans_le x1
  have xu : x ≤ y := Nat.floor_le (zero_le_one.trans y1)
  have yl : y ≤ 2*x := by
    have t : y < x+1 := Nat.lt_floor_add_one _
    linarith
  have q : (Q:ℝ)=(x^2)^m*x^4 := by unfold Q x;push_cast;rfl
  have room : (Q:ℝ)^16 ≤ r := by
    rw [q,← pow_mul,← pow_add,← pow_mul]
    refine (pow_le_pow_left₀ xp.le xu _).trans_eq ?_
    change y^degree m=(r:ℝ)
    unfold y
    rw [← Real.rpow_natCast _ (degree m),← Real.rpow_mul rp.le,exponent,
      one_div,inv_mul_cancel₀ (by unfold degree;positivity),Real.rpow_one]
  have q1 : 1 ≤ (Q:ℝ) := by
    rw [q]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ x1)) (one_le_pow₀ x1)
  have x2 : x^2 ≤ r := by
    refine (pow_le_pow_right₀ x1 (by decide : 2 ≤ 4)).trans ?_
    refine le_trans ?_ ((le_self_pow₀ q1 (by decide : (16:ℕ) ≠ 0)).trans room)
    rw [q];exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ x1))
  let H := ⌈(r:ℝ)/x^2⌉₊
  have lower : (r:ℝ)/x^2 ≤ H := Nat.le_ceil _
  have h1 := (one_le_div (by positivity : 0 < x^2)).mpr x2
  have hl : H ≤ r := Nat.ceil_le.mpr (div_le_self rp.le (one_le_pow₀ x1))
  have hh : 0 < H := by exact_mod_cast h1.trans lower
  have rr : r ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
  have qq : 0 < Q := by exact_mod_cast q1
  refine ⟨H,R,Q,x,hh,hl,rr,qq,⟨x1,q,room,lower,?_,?_⟩,?_⟩
  · have t : (H:ℝ) < (r:ℝ)/x^2+1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc]
    linarith
  · unfold R x;push_cast;rfl
  · rw [Real.rpow_neg rp.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ xp (zero_lt_one.trans_le y1)).mpr (by change 1*y ≤ 2*x; linarith)

#print axioms choose

end Lattice.BoxScale
