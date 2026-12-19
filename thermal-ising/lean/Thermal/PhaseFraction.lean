module

public import Thermal.LayerOrder
public import Thermal.Antialignment

/-!
# Selection from a supporting line

The local fraction estimate at the original exchange applies
even if the measured response lies outside the two ideal values.
Only the sign of the displacement is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Thermal.Specification Thermal.SquareSignal Thermal.Pure
open Thermal.Patterns Thermal.StripeSignal Thermal.PeriodicDefects Thermal.LocalSignal
open Thermal.WindowTest Thermal.TwoSignals Thermal.TiltedDensity Thermal.StationaryResponse
open Thermal.Crossing (separation)
open scoped Classical
namespace Thermal.PhaseFraction

variable {h : ℕ} {t : Bool} {J K β κ ε : ℝ} {S : Finset Plane} {μ ν : Law Plane}

theorem left (p : 0 < h) (b : 0 < β) (s : J < K) (a : At β J μ)
    (f : IsGibbs (dipolar K) β ν) (u : ∀ i, errorAt (stripe h t) i ν ≤ ε) :
    response μ - value h t ≤ 8*ε := by
  have w := Periodic.supports (s := 3) (by norm_num) b f u (by positivity)
    (repeats_stripe p t) J
  rw [abs_of_neg (sub_neg.mpr s),StripeSignal.signal_mean p,Periodic.pressure,Periodic.pressure] at w
  apply le_of_mul_le_mul_left _ (sub_pos.mpr s)
  apply le_of_mul_le_mul_left _ b
  linarith only [w,mul_le_mul_of_nonneg_left (ExchangeStrict.tangent b a K) b.le]

theorem right (p : 0 < h) (b : 0 < β) (s : K < J) (a : At β J μ)
    (f : IsGibbs (dipolar K) β ν) (u : ∀ i, errorAt (stripe h t) i ν ≤ ε) :
    value h t - response μ ≤ 8*ε := by
  have w := Periodic.supports (s := 3) (by norm_num) b f u (by positivity)
    (repeats_stripe p t) J
  rw [abs_of_pos (sub_pos.mpr s),StripeSignal.signal_mean p,Periodic.pressure,Periodic.pressure] at w
  apply le_of_mul_le_mul_left _ (sub_pos.mpr s)
  apply le_of_mul_le_mul_left _ b
  linarith only [w,mul_le_mul_of_nonneg_left (ExchangeStrict.tangent b a K) b.le]

theorem proportion (p : 0 < h) (t : Bool) (S : Finset Plane) (a : Invariant μ) :
    |separation h * chance μ (orbit h t) (neighborhood h S) 0 -
      (response μ - value h t)| ≤ 4 * chance μ (both h t) (neighborhood h S) 0 := by
  have r := WindowTest.continuous (orbit h t) (neighborhood h S) 0
  have c := LocalSignal.cont (period h)
  have v := LayerOrder.rare μ (f := fun x => separation h * failed (orbit h t) (neighborhood h S) 0 x -
    (read (period h) x - value h t)) ((continuous_const.mul r).sub (c.sub continuous_const))
    (LayerOrder.narrow p t S)
  have i := r.integrable_of_hasCompactSupport (μ := (μ : Measure State))
    (HasCompactSupport.of_compactSpace _)
  have j := c.integrable_of_hasCompactSupport (μ := (μ : Measure State))
    (HasCompactSupport.of_compactSpace _)
  have k : Integrable (fun x => read (period h) x - value h t) (μ : Measure State) :=
    j.sub (integrable_const _)
  rw [integral_sub (i.const_mul _) k,integral_const_mul,PeriodicDefects.expectation,
    integral_sub j (integrable_const _),LocalSignal.mean (period_pos p) a,
    integral_const,probReal_univ,one_smul] at v
  exact v

theorem either (h : ℕ) (t : Bool) (S : Finset Plane) (μ : Law Plane) :
    chance μ (orbit h t) S 0 + chance μ (orbit (h+1) t) S 0 ≤ 1 + chance μ (both h t) S 0 := by
  have i (P : State → Prop) : Integrable (failed P S 0) (μ : Measure State) :=
    (WindowTest.continuous P S 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have k : ∀ x, failed (orbit h t) S 0 x + failed (orbit (h+1) t) S 0 x ≤ 1 + failed (both h t) S 0 x := by
    intro x
    have v : (0:Plane) ∈ defects (orbit h t) S x → (0:Plane) ∈ defects (orbit (h+1) t) S x →
        (0:Plane) ∈ defects (both h t) S x := by
      intro a b q w
      exact w.elim (a q) (b q)
    unfold failed
    split_ifs <;> norm_num
    grind
  have e := integral_mono ((i _).add (i _)) ((integrable_const _).add (i _)) k
  simp only [Pi.add_apply,integral_add (i _) (i _),integral_add (integrable_const _) (i _),
    integral_const,probReal_univ,one_smul,PeriodicDefects.expectation] at e
  exact e

theorem smaller (h : ℕ) (P : State → Prop) (S : Finset Plane) (a : Invariant μ) (i : Plane) :
    chance μ P S i ≤ chance μ P (neighborhood h S) 0 := by
  rw [PeriodicDefects.uniform a]
  refine measureReal_mono ?_
  intro x e
  exact WindowTest.transfer Finset.subset_union_left (fun _ _ => rfl) e

theorem errors (p : 0 < h) (c : Price h t J S κ) (temp : 0 < β) (a : At β J μ) :
    chance μ (both h t) (neighborhood h S) 0 ≤ exp (1-β*κ) := by
  have e := PeriodicDefects.sharp_rate temp (period_pos p)
    (show both h t (stripe h t) from Or.inl (reference h t)) (fun _ r => common p r) c a.1 a.2 0
  simpa using e

theorem low (p : 0 < h) (c : Price h t J S κ) (temp : 0 < β) (a : At β J μ)
    (s : J < K) (f : IsGibbs (dipolar K) β ν) (u : ∀ i, errorAt (stripe h t) i ν ≤ ε) (i : Plane) :
    separation h * chance μ (orbit h t) S i ≤ 8*ε + 5*exp (1-β*κ) := by
  have l := left p temp s a f u
  have d := errors p c temp a
  have e := (abs_le.mp (proportion p t S a.2)).2
  have v := mul_le_mul_of_nonneg_left (smaller h (orbit h t) S a.2 i) (TwoSignals.positive p).le
  linarith only [l,d,e,v,exp_pos (1-β*κ)]

theorem high (p : 0 < h) (c : Price h t J S κ) (temp : 0 < β) (a : At β J μ)
    (s : K < J) (f : IsGibbs (dipolar K) β ν) (u : ∀ i, errorAt (stripe (h+1) t) i ν ≤ ε) (i : Plane) :
    separation h * chance μ (orbit (h+1) t) S i ≤ 8*ε + 5*exp (1-β*κ) := by
  have l := right (Nat.succ_pos h) temp s a f u
  have d := errors p c temp a
  have e := (abs_le.mp (proportion p t S a.2)).1
  have z := mul_le_mul_of_nonneg_left (either h t (neighborhood h S) μ) (TwoSignals.positive p).le
  have v := mul_le_mul_of_nonneg_left (smaller h (orbit (h+1) t) S a.2 i) (TwoSignals.positive p).le
  have r := (mul_le_mul_of_nonneg_right (Crossing.separation_bounds p).2
    (show 0 ≤ chance μ (both h t) (neighborhood h S) 0 from measureReal_nonneg))
  have g : value (h+1) t - value h t = separation h := StripeSignal.gap p t
  linarith only [l,d,e,v,z,r,g]

end Thermal.PhaseFraction
