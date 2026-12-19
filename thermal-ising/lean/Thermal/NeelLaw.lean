module

public import Thermal.Antialignment

/-!
# The unique stationary limit at minimal exchange signal

An antialigned configuration is determined by one bit. The invariance
of the law under a unit translation fixes the two weights.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Thermal.Specification Thermal.SquareSignal
open Thermal.Pure Thermal.PeriodicDefects Thermal.TiltedDensity Thermal.StripeSignal
open Thermal.StationaryResponse Thermal.TranslationAverage
open scoped Classical
open Thermal.Antialignment Thermal.CylinderLimit
namespace Thermal.NeelLaw

def neel := stripe 1 true
def alternating (x : State) := ∀ i, x (i+east) = !(x i) ∧ x (i+north) = !(x i)
def reverse (x : State) : State := fun i => !(x i)

def mixture := ResponseInterval.mix (a := 1/2) (by norm_num) (by norm_num)
  (frozen neel) (frozen (slide east neel))

theorem pattern : alternating neel := by
  intro i
  constructor <;> rw [Bool.eq_iff_iff] <;> simp [neel,stripe,phase,east,north] <;> omega

theorem translate {x : State} (t : alternating x) : slide east x = reverse x :=
  funext fun i => (t i).1

theorem twice (x : State) : reverse (reverse x) = x := by ext; simp [reverse]

theorem rev {x : State} (t : alternating x) : alternating (reverse x) := by
  intro i
  simp [reverse,(t i).1,(t i).2]

theorem propagate {p : ℤ → Prop} (h : p 0) (s : ∀ z, p z ↔ p (z+1)) (n : ℤ) :
    p n := by
  induction n using Int.induction_on with
  | zero => exact h
  | succ n k => exact (s _).mp k
  | pred n k => exact (s _).mpr (by simpa using k)

theorem unique {x y : State} (a : alternating x) (b : alternating y) (e : x 0 = y 0) :
    x = y := by
  have w (i : Plane) : x i = y i ↔ x (i+east) = y (i+east) := by
    simp [(a i).1,(b i).1]
  have z (i : Plane) : x i = y i ↔ x (i+north) = y (i+north) := by
    simp [(a i).2,(b i).2]
  have h (n : ℤ) : x ![n,0] = y ![n,0] := by
    apply propagate (p := fun j => x ![j,0] = y ![j,0]) (by
      simpa only [show (![0,0] : Plane) = 0 by ext i; fin_cases i <;> rfl] using e)
    intro j
    rw [show ![j+1,(0:ℤ)] = ![j,0]+east by ext i; fin_cases i <;> simp [east]]
    exact w _
  ext i
  have k (n : ℤ) : x ![i 0,n] = y ![i 0,n] := by
    apply propagate (p := fun j => x ![i 0,j] = y ![i 0,j]) (h _)
    intro j
    rw [show ![i 0,j+1] = ![i 0,j]+north by ext r; fin_cases r <;> simp [north]]
    exact z _
  exact (show ![i 0,i 1] = i by ext r; fin_cases r <;> rfl) ▸ k (i 1)

theorem orbit {x : State} (t : alternating x) : x = neel ∨ x = reverse neel := by
  by_cases a : x 0 = neel 0
  · exact Or.inl (unique t pattern a)
  exact Or.inr (unique t (rev pattern) ((show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ a))

variable {μ : Law Plane}

theorem support (inv : Invariant μ) (p : response μ + 2 ≤ 0) :
    ∀ᵐ x ∂(μ : Measure State), alternating x := by
  have k (i z : Plane) (v : z ∈ steps) :
      ∀ᵐ x ∂(μ : Measure State), x (i+z) = !(x i) := by
    have e := (bond inv (i+z) v).trans p
    have f : (μ : Measure State) (equal (i+z) z) = 0 :=
      (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm e measureReal_nonneg)
    rw [ae_iff]
    refine measure_mono_null (fun x t => ?_) f
    change ¬x (i+z) = !(x i) at t
    change x (i+z) = x (i+z-z)
    rw [add_sub_cancel_right]
    exact (show ∀ u v : Bool, (¬u = !v) → u = v by decide) _ _ t
  unfold alternating
  exact ae_all_iff.mpr fun i => (k i east (by decide)).and (k i north (by decide))

theorem identify (inv : Invariant μ) (p : response μ + 2 ≤ 0) : μ = mixture := by
  apply means_injective
  funext g
  let m := (μ : Measure State)
  have h : (fun x => g x + g (slide east x)) =ᵐ[m] fun _ => g neel + g (slide east neel) := by
    filter_upwards [support inv p] with x hx
    rw [translate hx,translate pattern]
    rcases orbit hx with e|e
    · rw [e]
    rw [e,twice,add_comm]
  have a := integral_congr_ae h
  have v : Integrable (fun x => g (slide east x)) m :=
    (g.continuous.comp (TranslationAverage.cont east)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (Mixing.integrable_test μ g) v,fixed_of_invariant inv east g g.continuous,
    integral_const,probReal_univ,one_smul] at a
  have e := ResponseInterval.mean (a := 1/2) (by norm_num) (by norm_num)
    (frozen neel) (frozen (slide east neel)) g.continuous
  change means mixture g = (1/2)*means (frozen neel) g +
    (1-1/2)*means (frozen (slide east neel)) g at e
  rw [e,CylinderLimit.value,CylinderLimit.value,means]
  linarith only [a]

theorem limit {ι : Type*} {l : Filter ι} {ν : ι → Law Plane} {ε : ι → ℝ}
    (d : Tendsto ε l (𝓝 0))
    (v : ∀ᶠ i in l, Invariant (ν i) ∧ response (ν i) + 2 ≤ ε i) :
    Tendsto ν l (𝓝 mixture) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ p
  apply identify
  · intro a
    apply preserving (a := a)
    exact (TranslationAverage.closed a).mem_of_mapClusterPt p
      (v.mono fun _ k => fixed_of_invariant k.1 a)
  apply le_of_forall_pos_le_add
  intro δ b
  rw [zero_add]
  refine (isClosed_le (StationaryResponse.cont.add continuous_const) continuous_const).mem_of_mapClusterPt
    p ?_
  filter_upwards [v,d.eventually (gt_mem_nhds b)] with i h u
  exact h.2.trans u.le

theorem selection {J : ℝ} {K ε : ℝ → ℝ}
    (d : Tendsto ε atTop (𝓝 0)) (q : ∀ᶠ β in atTop,
      J < K β ∧ ∃ ν, IsGibbs (dipolar (K β)) β ν ∧ ∀ i, errorAt neel i ν ≤ ε β) :
    (∀ᶠ β in atTop, ∀ μ, At β J μ → ∀ i, ∀ z ∈ steps,
      (μ : Measure State).real (equal i z) ≤ 8*ε β) ∧
    (∀ μ : ℝ → Law Plane, (∀ᶠ β in atTop, At β J (μ β)) → Tendsto μ atTop (𝓝 mixture)) := by
  have k : ∀ᶠ β in atTop, ∀ μ, At β J μ → response μ + 2 ≤ 8*ε β := by
    filter_upwards [q,eventually_gt_atTop (0:ℝ)] with β h b
    obtain ⟨s,ν,f,t⟩ := h
    exact fun _ h => Antialignment.support b s h f t
  refine ⟨k.mono (fun β b μ h i z e => (bond h.2 i e).trans (b μ h)),?_⟩
  intro μ h
  exact limit (ε := fun β => 8*ε β) (by simpa using d.const_mul 8)
    ((k.and h).mono fun _ p => ⟨p.2.2,p.1 _ p.2⟩)

end Thermal.NeelLaw
