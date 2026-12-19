module

public import Lattice.EntropyAbsoluteMean

/-!
# Mean-absolute entropy sampling under arbitrary cooling

The one-sided entropy comparison is valid for every sequence of shifts.
Selecting a violating shift whenever one exists therefore upgrades it to
an eventual uniform lower bound. Zero shift mean gives the full
mean-absolute conclusion.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms Lattice.Symbol
open Lattice.SamplingFloor (error)
open Lattice.ShiftTrace (mean)
open Lattice.EntropySampling (Observable)
namespace Lattice.EntropyAbsolute

variable {d : Type*} [Fintype d]

/-- The lower bound holds simultaneously for every shift, even when the
sample scale, temperature, and choice of entropy observable vary. -/
theorem eventual_lower (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ unitCell,
      -ε ≤ error (q n) bnd (L n) θ := by
  intro ε hε
  by_contra h
  let Bad (n : ℕ) := ∃ θ : d → ℝ, θ ∈ unitCell ∧ error (q n) bnd (L n) θ < -ε
  have bad : ∃ᶠ n in atTop, ¬ (∀ θ ∈ unitCell, -ε ≤ error (q n) bnd (L n) θ) := by
    simpa only [Filter.Frequently,not_not] using h
  have often : ∃ᶠ n in atTop, Bad n := by
    refine bad.mono (fun n hn => ?_)
    push Not at hn
    exact hn
  let θ := fun n => if g : Bad n then Classical.choose g else (0 : d → ℝ)
  have ht : ∀ n, θ n ∈ unitCell := by
    intro n
    unfold θ
    split
    · rename_i g
      exact (Classical.choose_spec g).1
    · simp [unitCell]
  have selected : ∃ᶠ n in atTop, error (q n) bnd (L n) (θ n) < -ε := by
    refine often.mono (fun n hn => ?_)
    have e : θ n = Classical.choose hn := by simp [θ,hn]
    rw [e]
    exact (Classical.choose_spec hn).2
  obtain ⟨_,_,ev⟩ := EntropySampling.bounds D op bnd smooth large size ht me null nonneg cool p Q
    (ε/3) (by positivity)
  have good : ∀ᶠ n in atTop, -ε ≤ error (q n) bnd (L n) (θ n) := by
    exact ev.mono (fun n hn => by linarith only [hn.1,hn.2.1,hε])
  obtain ⟨n,a,b⟩ := (selected.and_eventually good).exists
  exact a.not_ge b

/-- Every cooling entropy observable in the comparison has vanishing mean
absolute sampling error, with no additional assumptions on the observable. -/
theorem mean_absolute (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    Tendsto (fun n => ∫ θ in unitCell, |error (q n) bnd (L n) θ|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventual_lower D op bnd smooth large size me null nonneg cool p Q
    (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact (mean_abs_from_lower op bnd (size n) (by positivity : 0 ≤ ε/4) (q n) hn).trans_lt
    (by linarith)

/-- For any deterministic proposed target, convergence of the signed
shift mean to that target is equivalent to mean-absolute convergence of
the normalized sample trace to the target. -/
theorem target_iff (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) (P : ℕ → ℝ) :
    Tendsto (fun n => ∫ θ in unitCell,
      |areaInv d (L n)*q n (sites bnd (L n) θ)-P n|) atTop (𝓝 0) ↔
    Tendsto (fun n => areaInv d (L n)*mean (q n) (sites bnd (L n))-P n) atTop (𝓝 0) := by
  constructor
  · intro v
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _)
      (fun n => (target_comparison op bnd (size n) (q n) (P n)).1) v
  · intro v
    have a := mean_absolute D op bnd smooth large size me null nonneg cool p Q
    have b : Tendsto (fun n =>
        |areaInv d (L n)*mean (q n) (sites bnd (L n))-P n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using v.abs
    have g := a.add b
    rw [add_zero] at g
    exact squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _))
      (fun n => (target_comparison op bnd (size n) (q n) (P n)).2) g

#print axioms eventual_lower
#print axioms mean_absolute
#print axioms target_iff

end Lattice.EntropyAbsolute
