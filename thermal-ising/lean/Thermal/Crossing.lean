module

public import Thermal.StripeSignal
public import Thermal.Cutoff

/-!
# A finite-volume criterion for an exchange transition

The hypotheses separate the restricted-pressure estimates used to choose
the exchange from the local probability estimates at that exchange.
Neither an infinite-volume ordered state nor a derivative of the
physical pressure is an input.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit Thermal.Phase
open Thermal.SquareSignal Thermal.StripeSignal Thermal.Periodic Thermal.Cutoff
namespace Thermal.Crossing

/-- The spatial symmetries of a fixed pattern. -/
def Related (q : State) (i j : Plane) : Prop :=
  ∃ e : Plane ≃ Plane, (∀ x y, rad (e x - e y) = rad (x-y)) ∧ (∀ x, q (e x) = q x) ∧ e i = j

variable {s β ε δ J J₀ : ℝ} {h : ℕ} {t : Bool} (hs : ((2:ℕ):ℝ) < s)

def Ensemble (β : ℝ) (u : ℕ → ℝ) (q : State) (ε : ℝ) : Prop :=
  ∃ (W : KernelMixing.Kernel Plane) (ν : ℕ → Law Plane),
    (∀ i, ∀ᶠ n in atTop, balanced (inversePower hs (u n)) β i (ν n)) ∧
    Estimates q ε (Related q) W ν

def separation (h : ℕ) : ℝ := 2 / ((h:ℝ)*(h+1))

/-- Both pure laws occur at the same physical exchange J. -/
def Transition (β J : ℝ) (h : ℕ) (t : Bool) (ε δ : ℝ) : Prop :=
  (∃ μ ν : Law Plane,
    Ordered (inversePower hs J) β (stripe h t) ε (Related (stripe h t)) μ ∧
    Ordered (inversePower hs J) β (stripe (h+1) t) δ (Related (stripe (h+1) t)) ν ∧ μ ≠ ν) ∧
  β * (separation h - 8 * (ε+δ)) ≤
    derivWithin (pressure s β) (Ioi J) J - derivWithin (pressure s β) (Iio J) J ∧
  ¬ DifferentiableAt ℝ (pressure s β) J

theorem stripe_ne (pos : 0 < h) (t : Bool) : stripe h t ≠ stripe (h+1) t := by
  intro eq
  have comp := congrFun eq ![(h:ℤ),0]
  have a : (h:ℤ) / (h:ℤ) = 1 := Int.ediv_self (by omega)
  have b : (h:ℤ) / ((h:ℤ)+1) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  norm_num [stripe,phase,a,b] at comp

theorem separation_bounds (pos : 0 < h) : 0 < separation h ∧ separation h ≤ 1 := by
  have a : (1:ℝ) ≤ h := by exact_mod_cast pos
  unfold separation
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem transition_of_estimates (temp : 0 < β) (pos : 0 < h)
    (small : 8 * (ε + δ) < separation h)
    {u : ℕ → ℝ} (limit : Tendsto u atTop (𝓝 J))
    (low : Ensemble hs β u (stripe h t) ε)
    (high : Ensemble hs β u (stripe (h+1) t) δ) : Transition hs β J h t ε δ := by
  obtain ⟨W,ν,b,e⟩ := low
  obtain ⟨W',ν',b',e'⟩ := high
  obtain ⟨μ,q,_⟩ := exists_ordered (inversePower_affine hs) limit b e
  obtain ⟨ρ,r,_⟩ := exists_ordered (inversePower_affine hs) limit b' e'
  have distinctLaws := distinct q r (by linarith [(separation_bounds pos).2]) (stripe_ne pos t)
  have bound := stripe_jump pos t hs temp q.pure.1 r.pure.1 q.pin r.pin
  refine ⟨⟨μ,ρ,q,r,distinctLaws⟩,bound,?_⟩
  intro differentiable
  rw [differentiable.derivWithin (uniqueDiffWithinAt_Ioi J),
      differentiable.derivWithin (uniqueDiffWithinAt_Iio J),sub_self] at bound
  exact (mul_pos temp (sub_pos.mpr small)).not_ge bound

def shift (β J₀ : ℝ) (h : ℕ) (z : ℝ) := J₀ + z / (β * separation h)

/-- The estimates are only required along admissible finite-cutoff
roots. The conclusion has no reference to a restricted ensemble. -/
theorem tuned_transition {P D : ℕ → ℝ → ℝ} {radius error : ℕ → ℝ}
    {a b bound : ℝ} (temp : 0 < β) (pos : 0 < h) (small : 8 * (ε+δ) < separation h)
    (strip : StripData P D radius error a b bound)
    (initial : P 0 0 = 0) (nonneg : ∀ n, 0 ≤ error n) (summable : Summable error)
    (room : ∑' n, error n ≤ bound)
    (est : ∀ z : ℕ → ℝ, z 0 = 0 → (∀ n, P n (z n) = 0) → (∀ n, |z n| ≤ bound) →
      (∀ n, |z (n+1) - z n| ≤ error n) →
      Ensemble hs β (shift β J₀ h ∘ z) (stripe h t) ε ∧
      Ensemble hs β (shift β J₀ h ∘ z) (stripe (h+1) t) δ) :
    ∃ J, |J - J₀| ≤ (∑' n, error n) / (β * separation h) ∧ Transition hs β J h t ε δ := by
  obtain ⟨z,w,start,roots,bounds,steps,_,lim,tail⟩ :=
    tune_and_converge strip initial nonneg summable (by simpa using room)
  obtain ⟨low,high⟩ := est z start roots bounds steps
  have hp := mul_pos temp (separation_bounds pos).1
  have conv : Tendsto (shift β J₀ h ∘ z) atTop (𝓝 (shift β J₀ h w)) :=
    tendsto_const_nhds.add (lim.div_const _)
  refine ⟨_,?_,transition_of_estimates hs temp pos small conv low high⟩
  rw [shift,add_sub_cancel_left,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by simpa [start] using tail 0) hp.le

end Thermal.Crossing
