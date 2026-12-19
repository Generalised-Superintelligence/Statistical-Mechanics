module

public import Dipolar.WindowReading

/-!
# Simultaneous selection on a half-line of inverse temperatures

Select the roots and the two periodic phases independently at each
temperature. A pressure inequality gives continuity of the exchange.
Local approximation then gives continuity of the two energy readings.
Neither selection has to be continuous a priori.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.CellHamiltonian Dipolar.ThermalInput
open Dipolar.SpinProbe Dipolar.CenteredSquares Dipolar.ExpandingSquares
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Mixing
open Thermal.KernelMixing Thermal.SpatialCharge
open scoped Classical
open Dipolar.UniformDeletion Dipolar.StripeLimit Dipolar.GibbsStability
open Thermal.StripeSignal Thermal.TwinSlopes Thermal.Crossing Real Set
namespace Dipolar.ThermalArc

variable {a B x : ℝ} {h : ℕ} {t : Bool} {c : Choice h t} {w : ℝ → ℝ}
variable {q : Labels h t} {μ : Laws}

def coupling (h : ℕ) (t : Bool) (w : ℝ → ℝ) (x : ℝ) := current h t x (w x)

variable {O : OrbitPair}

structure Track (c : O.Setup) (w : ℝ → ℝ) (a B : ℝ) : Prop where
  positive : 0 < B
  decay : 0 < a
  small : ∀ x ∈ Ioi B, 32*exp (-(a*x)) ≤ O.gap
  bound : ∀ x ∈ Ioi B, SpinRates.error c x ≤ exp (-(a*x))
  uniform : ∀ x ∈ Ioi B, UniformCost.common c x
  tuned : ∀ x ∈ Ioi B, Good c x (w x)

theorem track (c : O.Setup) : ∃ w a B, Track c w a B := by
  let a := price c/2
  have p : 0 < a := half_pos (ThermalInput.positive c)
  have l : Tendsto (fun β => 32*exp (-(β*a))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (StripCooling.linear p))).const_mul (32:ℝ)
  have u : ∀ᶠ x in atTop, (0:ℝ) < x ∧ 32*exp (-(a*x)) ≤ O.gap ∧
      SpinRates.error c x ≤ exp (-(a*x)) ∧ UniformCost.common c x ∧ ∃ w, Good c x w := by
    filter_upwards [SpinCorner.estimates c,SpinRates.exponential c,UniformCost.uniform c,
      eventually_gt_atTop (0:ℝ),l.eventually (gt_mem_nhds c.data.sep)]
      with x g e k v d
    have b := g v
    obtain ⟨z,w,r⟩ := TunedStrip.construct b.rates (CellTest.base _) (CellTest.tests b)
    rw [mul_comm a]
    exact ⟨v,le_of_lt d,e,k,w,v,b,z,r⟩
  obtain ⟨B,f⟩ := eventually_atTop.mp u
  have g (x : ℝ) : ∃ y, x ∈ Ioi B → Good c x y := by
    by_cases d : B < x
    · obtain ⟨y,m⟩ := (f x d.le).2.2.2.2
      exact ⟨y,fun _ => m⟩
    exact ⟨0,fun v => False.elim (d v)⟩
  choose w s using g
  exact ⟨w,a,B,(f B le_rfl).1,p,fun x v => (f x (le_of_lt v)).2.1,
    fun x v => (f x (le_of_lt v)).2.2.1,fun x v => (f x (le_of_lt v)).2.2.2.1,s⟩

variable (p : Track c w a B)
include p

theorem offset (v : x ∈ Ioi B) :
    |center (exchange t h) (coupling h t w) x| ≤ (8 / separation h)*exp (-(a*x)) := by
  obtain ⟨b,m,z,r⟩ := p.tuned x v
  have k := (separation_bounds c.pos).1
  have d : |w x| ≤ 8*exp (-(a*x)) :=
    r.small.trans (mul_le_mul_of_nonneg_left (p.bound x v) (by norm_num))
  rw [TwinSlopes.center,SupportVector.offset,coupling,current,Crossing.shift,add_sub_cancel_left,
    mul_comm x (separation h),← div_div,← mul_div_assoc,mul_div_cancel_left₀ _ b.ne',abs_div,abs_of_pos k,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right d k.le

theorem branch {n : ℕ} (v : 0 < n) (d : SpinTable.state q.val = stripe n t)
    (s : ∀ x, Selected c x (w x) q (μ x)) : Branch a B n t (coupling h t w) μ := by
  refine ⟨v,fun x u => (StripeLimit.phase (s x) (p.tuned x u)).pure.1,?_,?_⟩
  · intro x u
    exact StripeLimit.periodic (s x) (p.tuned x u) (d.symm ▸ repeats_stripe v t)
  intro x u i
  rw [← d]
  exact ((StripeLimit.phase (s x) (p.tuned x u)).pin i).trans (p.bound x u)

theorem varies (s : ∀ x, Selected c x (w x) q (μ x))
    (d : ∀ x ∈ Ioi B, ContinuousAt (coupling h t w) x) : TangentCurve.varies B μ := by
  intro x v i j
  have e : ∀ᶠ y in 𝓝 x, Good c y (w y) ∧ Selected c y (w y) q (μ y) := by
    filter_upwards [Ioi_mem_nhds (show B < x from v)] with y u
    exact ⟨p.tuned y u,s y⟩
  exact WindowReading.limit e (p.uniform x v) (d x v) (PairReading.reads i j)

theorem arc :
    ∃ μ ν, Arc a B (exchange t h) h t (coupling h t w) μ ν ∧
      TangentCurve.varies B μ ∧ TangentCurve.varies B ν := by
  choose μ f using fun x => StripeLimit.select c x (w x) (rep c.pos t false)
  choose ν g using fun x => StripeLimit.select c x (w x) (rep c.pos t true)
  have k : Arc a B (exchange t h) h t (coupling h t w) μ ν :=
    ⟨p.positive,p.decay,p.small,fun _ => offset p,
      branch p c.pos (by simp [rep,SpinTable.pack]) f,
      branch p (Nat.succ_pos h) (by simp [rep,SpinTable.pack]) g⟩
  exact ⟨μ,ν,k,varies p f (fun _ => exchange_continuous k),
    varies p g (fun _ => exchange_continuous k)⟩

end Dipolar.ThermalArc
