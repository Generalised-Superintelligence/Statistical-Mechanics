module

public import Lattice.PolyEntropyCooling

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Symbol
open Lattice.SamplingFloor (error)
open Lattice.SamplingPoly (FlatBoundary)
open Lattice.EntropySampling (Observable)
open Continuum.FirstVariation (variation)

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d]

/-- Both observables remain uniformly bounded on the area scale over
every choice of occupation, positive Rényi order, scale and shift. -/
theorem observable_uniform (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : UnitAddTorus d → ℝ) (ha : Occupation a) (α : ℝ) (p : 0 < α)
        (q : Finset (d → ℤ) → ℝ), Observable ha p q →
      ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, |error q bnd L θ| ≤ C := by
  obtain ⟨C,hC,H⟩ := cost_uniform D op bnd flat
  have hM : 0 ≤ 2*Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨C*(2*Real.log 2),mul_nonneg hC hM,?_⟩
  intro a ha α p q hq L hL θ hθ
  have hc : ∀ S x, x ∉ S → |SiteChange.cost q S x| ≤ 2*Real.log 2 := by
    rcases hq with hq|hq
    · rw [hq]
      exact InsertionBound.entropy_excess_insert_all ha p
    · rw [hq]
      exact OuterTrace.entropyM_cost ha p
  exact (H L hL q _ hM hc θ hθ).2

theorem bounds (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D))
    (regular : interior (closure (region D)) = region D)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    DiscrepancyBounds.Bounds (fun n => error (q n) bnd (L n) (θ n))
      (fun n => areaInv d (L n) *
        (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
          Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n)))) :=
  DiscrepancyBounds.transfer
    (filled_bounds op bnd flat regular (Cooling.sea_meas me μ) p large ht)
    (observable_cooling D op bnd flat size ht me null nonneg cool p Q)
    (variance_cooling D op bnd flat size ht me null nonneg cool)

theorem variance_iff (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D))
    (regular : interior (closure (region D)) = region D)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    Tendsto (fun n => error (q n) bnd (L n) (θ n)) atTop (𝓝 0) ↔
      Tendsto (fun n => areaInv d (L n) *
        (Surface.excess (Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
          Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n)))) atTop (𝓝 0) :=
  DiscrepancyBounds.vanishing (bounds D op bnd flat regular large size ht me null nonneg cool p Q)

/-- The fixed-displacement criterion using the directional first
variation. In the polyhedral class every displacement satisfies it. -/
theorem criterion (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D))
    (regular : interior (closure (region D)) = region D)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    Tendsto (fun n => error (q n) bnd (L n) (θ n)) atTop (𝓝 0) ↔
      ∀ h, coeff (filled (Cooling.seaSet e μ)) h ≠ 0 →
        Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
          atTop (𝓝 (variation volume (region D) (vec h))) := by
  rw [variance_iff D op bnd flat regular large size ht me null nonneg cool p Q]
  obtain ⟨K,_,hK⟩ := SamplingPoly.flat_bound D op bnd flat
  let V := fun h : d → ℤ => variation volume (region D) (vec h)
  have ray (h : d → ℤ) (j : ℕ) (hj : 0 < j) :
      Tendsto (fun n => areaInv d (L n)*Sampling.volumeLoss (L n • D) (j • h))
        atTop (𝓝 ((j:ℝ)*V h)) := by
    dsimp [V]
    rw [← SamplingPoly.variation_scale D bnd flat _ (Nat.cast_pos.mpr hj),
      ← TubeCounting.direction_scale]
    exact SamplingPoly.continuum_limit D op bnd flat large (j • h)
  have a := Cooling.criterion (fun n => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bnd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bnd (L n)) (fun n => sampled bnd (L n))
    me null nonneg cool (fun n => areaInv d (L n))
    (fun n => ShiftTrace.area_nonnegative (size n)) θ V
    (fun n h => hK _ (size n) _ (ht n) h) ray
  simpa only [Sampling.weight,ne_eq,Complex.normSq_eq_zero,V] using a

/-- All positive Rényi orders, both observables, arbitrary unit-cell
shifts and arbitrary sequences of nonnegative temperatures tending
to zero: the area-normalized discrepancy vanishes. -/
theorem vanishing (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D))
    (regular : interior (closure (region D)) = region D)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    Tendsto (fun n => error (q n) bnd (L n) (θ n)) atTop (𝓝 0) :=
  (variance_iff D op bnd flat regular large size ht me null nonneg cool p Q).mpr
    (SamplingPoly.cooling D op bnd flat regular large size ht me null nonneg cool)

/-- The same conclusion is uniform over shifts, even if the shift is
chosen adversarially at each member of the cooling sequence. -/
theorem uniform_vanishing (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (flat : FlatBoundary (region D))
    (regular : interior (closure (region D)) = region D)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {α : ℝ} (p : 0 < α) {q : ℕ → Finset (d → ℤ) → ℝ}
    (Q : ∀ n, Observable (Cooling.valid me μ (T n)) p (q n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ unitCell,
      |error (q n) bnd (L n) θ| < ε := by
  intro ε hε
  by_contra hf
  have hfreq := Filter.not_eventually.mp hf
  let bad := fun n : ℕ => ∃ θ ∈ unitCell, ε ≤ |error (q n) bnd (L n) θ|
  have hb : ∃ᶠ n in atTop, bad n := by
    apply hfreq.mono
    intro n hn
    push Not at hn
    exact hn
  let θ : ℕ → d → ℝ := fun n => if h : bad n then h.choose else 0
  have hθ (n : ℕ) : θ n ∈ unitCell := by
    by_cases h : bad n
    · simpa only [θ,dite_eq_left h] using h.choose_spec.1
    · simpa only [θ,dite_eq_right h] using (zero_cell (d := d))
  have hbad (n : ℕ) (h : bad n) : ε ≤ |error (q n) bnd (L n) (θ n)| := by
    simpa only [θ,dite_eq_left h] using h.choose_spec.2
  have hv := vanishing D op bnd flat regular large size hθ me null nonneg cool p Q
  have hgood := Metric.tendsto_nhds.mp hv ε hε
  obtain ⟨n,hn,hg⟩ := (hb.and_eventually hgood).exists
  have hlt : |error (q n) bnd (L n) (θ n)| < ε := by
    simpa only [Real.dist_eq,sub_zero] using hg
  exact (not_lt_of_ge (hbad n hn)) hlt

#print axioms observable_uniform
#print axioms bounds
#print axioms criterion
#print axioms vanishing
#print axioms uniform_vanishing

end Lattice.PolyEntropy
