module

public import Lattice.OuterTraceRule
public import Lattice.TraceLimitEntropy
public import Lattice.ShiftTrace

/-!
# Half the mutual-information trace and the cooling limit

The exterior correction and its local insertion rule allow the symmetric
trace to inherit both the uniform entropy cost and the convergence of
the normalized shift discrepancy.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.SiteChange Lattice.LocalRule Lattice.Crystal Lattice.ConvexSample
open Lattice.Rescale Lattice.Atoms Lattice.Symbol
open Continuum.Renyi (entropy)
namespace Lattice.OuterTrace

section Bulk

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Countable G]
variable {q q' : Finset G → ℝ}

/-- An arbitrary term proportional to the number of sites cancels out
of the symmetric trace, after taking the exterior limit. -/
theorem qM_bulk_invariant (r : Rule q) (r' : Rule q') (c : ℝ)
    (bulk : ∀ S, q' S = q S+(S.card : ℝ)*c) (S : Finset G) :
    qM r' S = qM r S := by
  let U := InsertionLimit.exhaust G
  have hU : Exhausts U := fun i => InsertionLimit.exhaust_eventually i
  refine tendsto_nhds_unique (qM_tendsto r' hU S) ((qM_tendsto r hU S).congr' ?_)
  filter_upwards [(Finset.eventually_all S).mpr (fun i _ => hU i)] with n hn
  have hcard : ((U n \ S).card : ℝ)+(S.card : ℝ) = (U n).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (show S ⊆ U n from fun i hi => hn i hi)
  rw [bulk S,bulk (U n \ S),bulk (U n),← hcard]
  ring

end Bulk

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- Uniform convergence of inner insertion costs transfers to the entire
normalized shift discrepancy of the exterior trace. -/
theorem outer_shift_continuity (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {q : ℕ → Finset (d → ℤ) → ℝ} {q₀ : Finset (d → ℤ) → ℝ}
    (r : ∀ n, Rule (q n)) (r₀ : Rule q₀)
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ S x, x ∉ S →
      |cost (q n) S x-cost q₀ S x| ≤ ε) :
    Tendsto (fun n => areaInv d (L n) *
      ((outer (r n) (sites bnd (L n) (θ n)) -
        ShiftTrace.mean (outer (r n)) (sites bnd (L n))) -
       (outer r₀ (sites bnd (L n) (θ n)) -
        ShiftTrace.mean (outer r₀) (sites bnd (L n))))) atTop (𝓝 0) :=
  ShiftTrace.continuity_of_cost D op bnd smooth (fun n => outer (r n)) (outer r₀)
    size ht (outer_uniform r r₀ lim)

/-- The convergence also transfers to the half mutual-information trace. -/
theorem qM_shift_continuity (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {q : ℕ → Finset (d → ℤ) → ℝ} {q₀ : Finset (d → ℤ) → ℝ}
    (r : ∀ n, Rule (q n)) (r₀ : Rule q₀)
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ S x, x ∉ S →
      |cost (q n) S x-cost q₀ S x| ≤ ε) :
    Tendsto (fun n => areaInv d (L n) *
      ((qM (r n) (sites bnd (L n) (θ n)) -
        ShiftTrace.mean (qM (r n)) (sites bnd (L n))) -
       (qM r₀ (sites bnd (L n) (θ n)) -
        ShiftTrace.mean (qM r₀) (sites bnd (L n))))) atTop (𝓝 0) :=
  ShiftTrace.continuity_of_cost D op bnd smooth (fun n => qM (r n)) (qM r₀)
    size ht (qM_uniform r r₀ lim)

/-- Exterior Rényi entropy change relative to the full lattice trace. -/
def entropyOuter (ha : Occupation a) {α : ℝ} (hα : 0 < α) : Finset (d → ℤ) → ℝ :=
  outer (TraceLimit.entropy_trace_rule ha hα)

/-- The half mutual-information trace for a Rényi order. -/
def entropyM (ha : Occupation a) {α : ℝ} (hα : 0 < α) : Finset (d → ℤ) → ℝ :=
  qM (TraceLimit.entropy_trace_rule ha hα)

def entropyM_rule (ha : Occupation a) {α : ℝ} (hα : 0 < α) :
    Rule (entropyM ha hα) :=
  qM_rule (TraceLimit.entropy_trace_rule ha hα)

theorem entropyM_rule_cap (ha : Occupation a) {α : ℝ} (hα : 0 < α) :
    (entropyM_rule ha hα).K = 2*Real.log 2 :=
  TraceLimit.entropy_trace_rule_cap ha hα

@[simp] theorem entropyM_empty (ha : Occupation a) {α : ℝ} (hα : 0 < α) :
    entropyM ha hα ∅ = 0 :=
  qM_empty _ (SiteTrace.trace_empty ha (entropy α))

theorem entropyM_tendsto (ha : Occupation a) {α : ℝ} (hα : 0 < α)
    {U : ℕ → Finset (d → ℤ)} (hU : Exhausts U) (S : Finset (d → ℤ)) :
    Tendsto (fun n => (SiteTrace.trace ha (entropy α) S +
      SiteTrace.trace ha (entropy α) (U n \ S) - SiteTrace.trace ha (entropy α) (U n))/2)
      atTop (𝓝 (entropyM ha hα S)) :=
  qM_tendsto (TraceLimit.entropy_trace_rule ha hα) hU S

theorem entropyM_excess_eq (ha : Occupation a) {α : ℝ} (hα : 0 < α) (S : Finset (d → ℤ)) :
    qM (TraceLimit.entropy_excess_rule ha hα) S = entropyM ha hα S := by
  refine qM_bulk_invariant (TraceLimit.entropy_trace_rule ha hα)
    (TraceLimit.entropy_excess_rule ha hα) (-∫ t, entropy α (a t)) (fun A => ?_) S
  unfold SiteTrace.excess
  ring

theorem entropyM_cost (ha : Occupation a) {α : ℝ} (hα : 0 < α)
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |cost (entropyM ha hα) S x| ≤ 2*Real.log 2 := by
  have h := (entropyM_rule ha hα).bounded hx
  rwa [entropyM_rule_cap] at h

/-- The mutual-information trace has the same uniform area-normalized
shift bound as the entropy trace. -/
theorem entropyM_shift_bound (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : UnitAddTorus d → ℝ) (ha : Occupation a)
      (α : ℝ) (hα : 0 < α), ∀ (L : ℝ), 1 ≤ L → ∀ θ ∈ unitCell,
        (∀ φ ∈ unitCell,
          |areaInv d L*(entropyM ha hα (sites bnd L θ)-entropyM ha hα (sites bnd L φ))| ≤ C) ∧
        |areaInv d L*(entropyM ha hα (sites bnd L θ) -
          ShiftTrace.mean (entropyM ha hα) (sites bnd L))| ≤ C := by
  obtain ⟨C,hC,H⟩ := ShiftTrace.uniform D op bnd smooth
  have M : 0 ≤ 2*Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨C*(2*Real.log 2),mul_nonneg hC M,?_⟩
  intro a ha α hα L p θ hθ
  exact H L p (entropyM ha hα) (2*Real.log 2) M (entropyM_cost ha hα) θ hθ

theorem entropyM_uniform {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a) {α : ℝ} (hα : 0 < α)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ S x, x ∉ S →
      |cost (entropyM (hb n) hα) S x-cost (entropyM ha hα) S x| ≤ ε :=
  qM_uniform (fun n => TraceLimit.entropy_trace_rule (hb n) hα)
    (TraceLimit.entropy_trace_rule ha hα) (TraceLimit.entropy_trace_uniform hb ha lim hα)

variable {e : UnitAddTorus d → ℝ} {μ : ℝ} {α : ℝ}

theorem cooling_entropyOuter_uniform (me : Measurable e) (null : volume {t | e t = μ} = 0)
    (hα : 0 < α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in 𝓝[≥] (0:ℝ), ∀ S x, x ∉ S →
      |cost (entropyOuter (Cooling.valid me μ T) hα) S x-
        cost (entropyOuter (sea (Cooling.sea_meas me μ)) hα) S x| ≤ ε :=
  outer_uniform (fun T => TraceLimit.entropy_trace_rule (Cooling.valid me μ T) hα)
    (TraceLimit.entropy_trace_rule (sea (Cooling.sea_meas me μ)) hα)
      (TraceLimit.cooling_entropy_trace_uniform me null hα)

theorem cooling_entropyM_uniform (me : Measurable e) (null : volume {t | e t = μ} = 0)
    (hα : 0 < α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in 𝓝[≥] (0:ℝ), ∀ S x, x ∉ S →
      |cost (entropyM (Cooling.valid me μ T) hα) S x-
        cost (entropyM (sea (Cooling.sea_meas me μ)) hα) S x| ≤ ε :=
  qM_uniform (fun T => TraceLimit.entropy_trace_rule (Cooling.valid me μ T) hα)
    (TraceLimit.entropy_trace_rule (sea (Cooling.sea_meas me μ)) hα)
      (TraceLimit.cooling_entropy_trace_uniform me null hα)

/-- Cooling transfers the pointwise-shift discrepancy of half mutual
information to the zero-temperature discrepancy, at arbitrary varying
sample scales and shifts. -/
theorem cooling_entropyM_shift (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (me : Measurable e) (null : volume {t | e t = μ} = 0) (hα : 0 < α)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {L : ℕ → ℝ} (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) :
    Tendsto (fun n => areaInv d (L n) *
      ((entropyM (Cooling.valid me μ (T n)) hα (sites bnd (L n) (θ n)) -
        ShiftTrace.mean (entropyM (Cooling.valid me μ (T n)) hα) (sites bnd (L n))) -
       (entropyM (sea (Cooling.sea_meas me μ)) hα (sites bnd (L n) (θ n)) -
        ShiftTrace.mean (entropyM (sea (Cooling.sea_meas me μ)) hα) (sites bnd (L n)))))
      atTop (𝓝 0) := by
  have hT : Tendsto T atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cool,Eventually.of_forall nonneg⟩
  exact ShiftTrace.continuity_of_cost D op bnd smooth
    (fun n => entropyM (Cooling.valid me μ (T n)) hα)
    (entropyM (sea (Cooling.sea_meas me μ)) hα) size ht
    (fun ε p => hT.eventually (cooling_entropyM_uniform me null hα ε p))

#print axioms qM_bulk_invariant
#print axioms outer_shift_continuity
#print axioms qM_shift_continuity
#print axioms entropyM_excess_eq
#print axioms entropyM_shift_bound
#print axioms cooling_entropyOuter_uniform
#print axioms cooling_entropyM_uniform
#print axioms cooling_entropyM_shift

end Lattice.OuterTrace
