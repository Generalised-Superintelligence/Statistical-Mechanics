module

public import Dipolar.OrbitExpansion
public import Thermal.PowerJump

/-!
# Periodic energy and exchange readings along a two-orbit transition
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.ThermalInput Dipolar.ThermalArc Dipolar.StripeLimit Dipolar.UniformDeletion
open Dipolar.OrbitSlopes Dipolar.TwoOrbits
open Thermal Thermal.SquareSignal Thermal.Periodic Thermal.TwinSlopes
open scoped Classical
open Dipolar.OrbitUniqueness Dipolar.OrbitExpansion
open Thermal.EnergyProfile Thermal.PairReading Thermal.Clapeyron Thermal.ExpClose
namespace Dipolar.OrbitReadings

variable {O : OrbitPair} {a b x y B : ℝ} {J : ℝ → ℝ} {f : O.Label → Laws}
variable (k : TwoOrbits.Curve O a b J f) (c : O.Setup)

def common (O : OrbitPair) (J : ℝ → ℝ) (x : ℝ) := pressure O.R.s x (J x⁻¹)
def center (O : OrbitPair) (J : ℝ → ℝ) (x : ℝ) := x * (J x⁻¹ - O.J)
def difference (c : O.Setup) (f : O.Label → Laws) (x : ℝ) :=
  signalAt c f (high c) x - signalAt c f (low c) x

theorem invariant_of_symmetry {μ : Pure.Law Plane} {H : ℕ} {q : State}
    (s : PhasePath.symmetric q μ) (r : Periodic.Repeats H q) : PairReading.invariant μ H := by
  intro i j t
  let e := Equiv.addRight (H • t)
  have a : CenteredSquares.Isometry e := fun u v => by
    change Grid.rad (u+H • t-(v+H • t)) = Grid.rad (u-v)
    rw [add_sub_add_right_eq_sub]
  have h := s e a (fun i => r i t) (PairReading.test (e i) (e j))
  have m : PhasePath.moved e (PairReading.test (e i) (e j)) = PairReading.test i j := by
    ext u
    change Cuts.pair (CenteredSquares.move e u) (e i) (e j) = Cuts.pair u i j
    simp only [Cuts.pair,Cuts.sign,CenteredSquares.move,Equiv.symm_apply_apply]
  rw [m] at h
  exact h

include k

theorem period (q : O.Label) (u : b < x) : PairReading.invariant (f q x) (c.n+1) := by
  have o := k.positive.trans u
  have r := k.atTemperature x⁻¹ ⟨inv_pos.mpr o,(inv_lt_inv₀ o k.positive).mpr u⟩
  simp only [inv_inv] at r
  obtain ⟨_,_,⟨_,s⟩,_⟩ := r
  exact invariant_of_symmetry (s q).2.2 (OrbitSignal.repeats (c.period _ q.property))

theorem signal (q : O.Label) (u : b < x) :
    |signalAt c f q x - baseSignal c q| ≤ 8*exp (-(a*x)) :=
  pinned_response ((point k u).1 q).pin (Nat.succ_pos _)

theorem supporting (q : O.Label) (h : b ≤ B) :
    support B (common O J) (center O J) (thermal c f q) (signalAt c f q) := by
  intro x u y v
  have i := h.trans_lt u
  exact SupportVector.tangent O.R.dim O.J (k.positive.trans i)
    (k.positive.trans (h.trans_lt v)) (Nat.succ_pos _) ((point k i).1 q).pure.1 (period k c q i) _

theorem planes (h : b < B) :
    Planes B (O.gap-16*exp (-(a*B))) (common O J) (center O J)
      (thermal c f (low c)) (thermal c f (high c))
      (signalAt c f (low c)) (signalAt c f (high c)) := by
  refine ⟨supporting k c _ h.le,supporting k c _ h.le,sub_pos.mpr (point k h).2,?_⟩
  intro x u y v
  have g : baseSignal c (high c) - baseSignal c (low c) = O.gap := OrbitSignal.separation c
  have d (t : ℝ) (l : B < t) : exp (-(a*t)) ≤ exp (-(a*B)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left l.le k.decay.le))
  linarith only [(abs_le.mp (signal k c (low c) (h.trans u))).2,
    (abs_le.mp (signal k c (high c) (h.trans v))).1,d x u,d y v,g]

theorem varies (q : O.Label) : TangentCurve.varies b (f q) := by
  intro x u i j
  have a : ContinuousAt (f q) x :=
    ((k.continuous q).1 x u).continuousAt (Ioi_mem_nhds (show b < x from u))
  exact (Specification.continuous_mean (PairReading.test i j).continuous).continuousAt.comp a

theorem differential (u : b < x) :
    HasDerivAt (center O J) (OrbitCurve.speed c f x) x ∧ 0 < difference c f x := by
  obtain ⟨B,h,l⟩ := exists_between u
  refine ⟨Clapeyron.derivative (planes k c h) l ?_ ?_ ?_ ?_,Clapeyron.positive (planes k c h) l l⟩
  · exact energy_continuous (varies k _ x u) _ _
  · exact energy_continuous (varies k _ x u) _ _
  · exact response_continuous (varies k _ x u) _
  · exact response_continuous (varies k _ x u) _

end Dipolar.OrbitReadings
