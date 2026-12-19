module

public import Thermal.EnergyProfile
public import Thermal.SupportVector
public import Thermal.Clapeyron
public import Thermal.Curve

/-!
# A temperature interval with two stripe laws

A uniform pinning estimate separates the exchange responses even at
different temperatures. The two supporting slopes therefore control
all secants. In particular the exchange is continuous before any
continuity of the Gibbs laws has been established.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
open Thermal.Specification Thermal.SquareSignal Thermal.StripeSignal Thermal.Pure
open Thermal.Periodic Thermal.Crossing Thermal.PairReading Thermal.EnergyProfile
open Thermal.SupportVector Thermal.Clapeyron
namespace Thermal.TwinSlopes

abbrev Laws := ℝ → Law Plane

def first (J₀ : ℝ) (h : ℕ) (μ : Laws) (x : ℝ) := PairReading.energy (dipolar J₀) (μ x) (2*h)
def second (h : ℕ) (μ : Laws) (x : ℝ) := response (μ x) (2*h)
def base (J₀ : ℝ) (h : ℕ) (t : Bool) := reference (dipolar J₀) (stripe h t) (2*h)
def center (J₀ : ℝ) (J : ℝ → ℝ) (x : ℝ) := offset J₀ x (J x)
def common (J : ℝ → ℝ) (x : ℝ) := pressure 3 x (J x)

structure Branch (a B : ℝ) (h : ℕ) (t : Bool) (J : ℝ → ℝ) (μ : Laws) : Prop where
  width : 0 < h
  gibbs : ∀ x ∈ Ioi B, IsGibbs (dipolar (J x)) x (μ x)
  per : ∀ x ∈ Ioi B, invariant (μ x) (2*h)
  pin : ∀ x ∈ Ioi B, ∀ i, errorAt (stripe h t) i (μ x) ≤ exp (-(a*x))

structure Arc (a B J₀ : ℝ) (h : ℕ) (t : Bool) (J : ℝ → ℝ) (μ ν : Laws) : Prop where
  positive : 0 < B
  decay : 0 < a
  small : ∀ x ∈ Ioi B, 32*exp (-(a*x)) ≤ separation h
  displacement : ∀ x ∈ Ioi B, |center J₀ J x| ≤ (8 / separation h) * exp (-(a*x))
  left : Branch a B h t J μ
  right : Branch a B (h+1) t J ν

variable {a B J₀ x : ℝ} {h : ℕ} {t : Bool} {J : ℝ → ℝ} {μ ν : Laws}

theorem horizontal (p : Branch a B h t J μ) (J₀ : ℝ) (u : x ∈ Ioi B) :
    |first J₀ h μ x - base J₀ h t| ≤ 2*ExchangeTest.normRow J₀ * exp (-(a*x)) :=
  pinned_energy (s := 3) (by norm_num) (p.pin x u) (Nat.mul_pos (by decide) p.width) _

theorem vertical (p : Branch a B h t J μ) (u : x ∈ Ioi B) :
    |second h μ x - value h t| ≤ 8*exp (-(a*x)) := by
  rw [← signal_mean p.width t]
  exact pinned_response (p.pin x u) (Nat.mul_pos (by decide) p.width)

theorem supports (p : Branch a B h t J μ) (v : 0 < B) (J₀ : ℝ) :
    support B (common J) (center J₀ J) (first J₀ h μ) (second h μ) :=
  fun _ u _ r => tangent (s₀ := 3) (by norm_num) J₀ (v.trans u) (v.trans r) (Nat.mul_pos (by decide) p.width)
    (p.gibbs _ u) (p.per _ u) _

variable (p : Arc a B J₀ h t J μ ν)
include p

theorem planes :
    Planes B (separation h/2) (common J) (center J₀ J) (first J₀ h μ)
      (first J₀ (h+1) ν) (second h μ) (second (h+1) ν) := by
  refine ⟨supports p.left p.positive _,supports p.right p.positive _,
    half_pos (separation_bounds p.left.width).1,?_⟩
  intro x u y v
  have g : value (h+1) t - value h t = separation h := gap p.left.width t
  linarith only [(abs_le.mp (vertical p.left u)).2,(abs_le.mp (vertical p.right v)).1,
    p.small x u,p.small y v,g]

theorem continuous (u : x ∈ Ioi B) : ContinuousAt (center J₀ J) x := by
  have c : 0 ≤ 2*ExchangeTest.normRow J₀ := mul_nonneg (by norm_num)
    (tsum_nonneg fun _ => abs_nonneg _)
  have hp {n : ℕ} {ρ : Laws} (r : Branch a B n t J ρ) (y : ℝ) (v : y ∈ Ioi B) :
      |first J₀ n ρ y| ≤ 2*ExchangeTest.normRow J₀ + |base J₀ n t| := by
    have e := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.decay.le (p.positive.trans v).le))
    have l := (horizontal r J₀ v).trans (mul_le_of_le_one_right c e)
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans l)
  apply Clapeyron.continuous (planes p) (C := 2*ExchangeTest.normRow J₀ + |base J₀ h t| +
    |base J₀ (h+1) t|) _ _ u
  · exact fun y v => (hp p.left y v).trans (le_add_of_nonneg_right (abs_nonneg _))
  · intro y v
    linarith only [hp p.right y v,abs_nonneg (base J₀ h t)]

theorem exchange_continuous (u : x ∈ Ioi B) : ContinuousAt J x := by
  have c := ((continuous p u).div continuousAt_id (p.positive.trans u).ne').const_add J₀
  apply c.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show B < x from u)] with y h
  change J y = J₀ + center J₀ J y / y
  rw [center,offset,mul_div_cancel_left₀ _ (p.positive.trans h).ne']
  ring

end Thermal.TwinSlopes
