module

public import Dipolar.OrbitSignal
public import Dipolar.PhasePath

/-!
# Supporting planes for an arbitrary pair of ordered families
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real
open Dipolar.SpinCutoff Dipolar.ThermalArc Dipolar.StripeLimit Dipolar.UniformDeletion
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Periodic Thermal.TwinSlopes
open Thermal.EnergyProfile Thermal.PairReading Thermal.Clapeyron
open scoped Classical
namespace Dipolar.OrbitSlopes

variable {O : OrbitPair} {c : O.Setup} {w : ℝ → ℝ} {a B x : ℝ}
variable {f : O.Label → Laws}

def Sample (c : O.Setup) (w : ℝ → ℝ) (f : O.Label → Laws) :=
  ∀ q x, Selected c x (w x) q (f q x)

theorem choose_laws (c : O.Setup) (w : ℝ → ℝ) : ∃ f, Sample c w f := by
  choose f s using fun (q : O.Label) x => StripeLimit.select c x (w x) q
  exact ⟨f,s⟩

def exchange (O : OrbitPair) (w : ℝ → ℝ) (x : ℝ) := O.current x (w x)
def displacement (O : OrbitPair) (w : ℝ → ℝ) := TwinSlopes.center O.J (exchange O w)
def along (O : OrbitPair) (w : ℝ → ℝ) (x : ℝ) := pressure O.R.s x (exchange O w x)

def thermal (c : O.Setup) (f : O.Label → Laws) (q : O.Label) (x : ℝ) :=
  PairReading.energy (O.R.potential O.J) (f q x) (c.n+1)

def signalAt (c : O.Setup) (f : O.Label → Laws) (q : O.Label) (x : ℝ) :=
  response (f q x) (c.n+1)

def baseEnergy (c : O.Setup) (q : O.Label) :=
  reference (O.R.potential O.J) (SpinTable.state q.val) (c.n+1)

def baseSignal (c : O.Setup) (q : O.Label) :=
  ExchangeBox.average (signal (SpinTable.state q.val)) (c.n+1)

abbrev low (c : O.Setup) := O.rep c.data.sep false
abbrev high (c : O.Setup) := O.rep c.data.sep true

variable (p : Track c w a B)
include p

theorem location (u : x ∈ Ioi B) :
    |displacement O w x| ≤ (8/O.gap) * exp (-(a*x)) := by
  obtain ⟨v,m,z,r⟩ := p.tuned x u
  have d : |w x| ≤ 8*exp (-(a*x)) :=
    r.small.trans (mul_le_mul_of_nonneg_left (p.bound x u) (by norm_num))
  rw [displacement,TwinSlopes.center,SupportVector.offset,exchange,OrbitPair.current,add_sub_cancel_left,
    mul_comm x O.gap,← div_div,← mul_div_assoc,mul_div_cancel_left₀ _ v.ne',abs_div,
    abs_of_pos c.data.sep,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right d c.data.sep.le

variable (s : Sample c w f)
include s

theorem branch (q : O.Label) (u : x ∈ Ioi B) :
    Phase.Ordered (O.R.potential (exchange O w x)) x (SpinTable.state q.val) (exp (-(a*x)))
      (Crossing.Related (SpinTable.state q.val)) (f q x) := by
  have h := StripeLimit.phase (s q x) (p.tuned x u)
  exact ⟨h.pure,fun i => (h.pin i).trans (p.bound x u),h.correlations,h.symmetry⟩

theorem horizontal (q : O.Label) (u : x ∈ Ioi B) :
    |thermal c f q x - baseEnergy c q| ≤ 2*strength O.R.s O.J * exp (-(a*x)) :=
  pinned_energy O.R.dim (branch p s q u).pin (Nat.succ_pos _) _

theorem vertical (q : O.Label) (u : x ∈ Ioi B) :
    |signalAt c f q x - baseSignal c q| ≤ 8*exp (-(a*x)) :=
  pinned_response (branch p s q u).pin (Nat.succ_pos _)

theorem supporting (q : O.Label) :
    support B (along O w) (displacement O w) (thermal c f q) (signalAt c f q) := by
  intro x u y v
  have r := StripeLimit.periodic (s q x) (p.tuned x u)
    (OrbitSignal.repeats (c.period _ q.2))
  exact SupportVector.tangent O.R.dim O.J (p.positive.trans u) (p.positive.trans v)
    (Nat.succ_pos _) (branch p s q u).pure.1 r _

theorem planes :
    Planes B (O.gap/2) (along O w) (displacement O w)
      (thermal c f (low c)) (thermal c f (high c))
      (signalAt c f (low c)) (signalAt c f (high c)) := by
  refine ⟨supporting p s _,supporting p s _,half_pos c.data.sep,?_⟩
  intro x u y v
  have g : baseSignal c (high c) - baseSignal c (low c) = O.gap := OrbitSignal.separation c
  linarith only [(abs_le.mp (vertical p s (low c) u)).2,(abs_le.mp (vertical p s (high c) v)).1,
    p.small x u,p.small y v,g]

theorem exchange_continuous (u : x ∈ Ioi B) : ContinuousAt (exchange O w) x := by
  have h : 0 ≤ 2*strength O.R.s O.J := mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
  have hp (q : O.Label) (y : ℝ) (v : y ∈ Ioi B) :
      |thermal c f q y| ≤ 2*strength O.R.s O.J + |baseEnergy c q| := by
    have e := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.decay.le (p.positive.trans v).le))
    have l := (horizontal p s q v).trans (mul_le_of_le_one_right h e)
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans l)
  have b : ContinuousAt (displacement O w) x := by
    apply Clapeyron.continuous (planes p s) (C := 2*strength O.R.s O.J +
      |baseEnergy c (low c)| + |baseEnergy c (high c)|) _ _ u
    · exact fun y v => (hp _ y v).trans (le_add_of_nonneg_right (abs_nonneg _))
    · intro y v
      linarith only [hp (high c) y v,abs_nonneg (baseEnergy c (low c))]
  apply ((b.div continuousAt_id (p.positive.trans u).ne').const_add O.J).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show B < x from u)] with y r
  change exchange O w y = O.J + displacement O w y / y
  rw [displacement,TwinSlopes.center,SupportVector.offset,mul_div_cancel_left₀ _ (p.positive.trans r).ne']
  ring

theorem continuous (q : O.Label) (u : x ∈ Ioi B) : ContinuousAt (f q) x := by
  have e : ∀ᶠ y in 𝓝 x, Good c y (w y) ∧ Selected c y (w y) q (f q y) := by
    filter_upwards [Ioi_mem_nhds (show B < x from u)] with y r
    exact ⟨p.tuned y r,s q y⟩
  exact CylinderLimit.weak fun _ _ g => WindowReading.limit e (p.uniform x u)
    (exchange_continuous p s u) g

theorem varies (q : O.Label) : TangentCurve.varies B (f q) :=
  fun _ u i j => (Specification.continuous_mean (PairReading.test i j).continuous).continuousAt.comp
    (continuous p s q u)

theorem zero (q : O.Label) :
    Tendsto (f q) atTop (𝓝 (CylinderLimit.frozen (SpinTable.state q.val))) := by
  have d : Tendsto (fun x => Real.exp (-(a*x))) atTop (𝓝 0) := by
    have l := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (StripCooling.linear p.decay))
    simpa only [Function.comp_def,mul_comm a] using l
  apply CylinderLimit.freeze d
  filter_upwards [eventually_gt_atTop B] with x u
  exact (branch p s q u).pin

end Dipolar.OrbitSlopes
