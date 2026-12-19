module

public import Lattice.CrystalTrace

/-!
# The sampling estimates and errors in terms of the two physical traces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
open Lattice.Cooling (valid occupation)
open Lattice.LevelChart (Coordinates lift)
open Lattice.LayerTransfer (variance)
open Lattice.CrystalTrace (Observable Symmetric)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal (unitCell)
open Lattice.EdgeFormula (cold)
open Lattice.CoolCriterion (exits kernel extra varianceError entropyError)
open Lattice.PulseLaw (excess)
open Continuum.Renyi (entropy)
open Continuum.Directions (Sphere)
namespace Lattice.CrystalDefect

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {g : UnitAddTorus d → ℝ}
  {mg : Measurable g} {x : Coordinates g} {f : ℝ → ℝ}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))}
  {P : Prop} {α t₀ : ℝ}
  {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ}

def Test (f : ℝ → ℝ) := f = variance ∨ ∃ α : ℝ, 0 < α ∧ f = entropy α

theorem traces (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (t : Test f)
    {s : ℝ} (pos : 0 ≤ s) :
    ∃! R, Symmetric (valid mg 0 s) f R := by
  rcases t with rfl|⟨α,hα,rfl⟩
  · have q := CrystalTrace.number_trace (valid mg 0 s)
    exact ⟨_,q,fun _ h => CrystalTrace.unique h q⟩
  · have q := CrystalTrace.entropy_trace (μ := 0) mg hg pos hα
    exact ⟨_,q,fun _ h => CrystalTrace.unique h q⟩

theorem sampling (hg : ContDiff ℝ ∞ (lift g)) (w : EdgeLaw.Laws mg bd P x τ)
    (t : Test f) (u : 0 < t₀) : EdgeSampling.Estimate bd P x τ t₀ f
      (fun s => Observable (valid mg 0 s) f) := by
  rcases t with rfl|⟨α,hα,rfl⟩
  · obtain ⟨ε,B,M,a,b,c,r⟩ := w.number _ u
    exact ⟨ε,B,M,a,b,c,fun l hl s hs R o => r l hl s hs R ((CrystalTrace.number_iff (valid mg 0 s)).mp o)⟩
  · obtain ⟨ε,B,M,a,b,c,r⟩ := w.entropy hα _ u
    exact ⟨ε,B,M,a,b,c,fun l hl s hs R o =>
      r l hl s hs R ((CrystalTrace.entropy_iff (mg := mg) (μ := 0) hg hs.1 hα).mp o)⟩

def error (bd : Bornology.IsBounded D) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (f : ℝ → ℝ)
    (L T : ℕ → ℝ) (θ : ℕ → d → ℝ) (Q : ℕ → Finset (d → ℤ) → ℝ) :=
  fun i => areaInv d (L i) * Q i (sites bd (L i) (θ i)) - cold D x τ f (L i) (T i)

variable [IsFiniteMeasure τ]

theorem number (x : Coordinates g)
    (o : ∀ i, Observable (valid mg 0 (T i)) variance (Q i)) :
    error bd x τ variance L T θ Q = varianceError bd x τ L T θ := by
  funext i
  rw [error,EdgeFormula.variance_formula,
    EdgeOscillation.eq ((CrystalTrace.number_iff (valid mg 0 (T i))).mp (o i))]
  rfl

theorem renyi (x : Coordinates g) (hα : 0 < α) :
    error bd x τ (entropy α) L T θ Q = entropyError bd x τ α (excess x τ α) L T θ Q := by
  funext i
  rw [error,EdgeFormula.entropy_formula x hα]
  rfl

/-- Criterion and exact variance cost, including the case where the
observables in the sequence alternate between the two definitions. -/
structure Result (bd : Bornology.IsBounded D) (x : Coordinates g)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) (f : ℝ → ℝ)
    (L T : ℕ → ℝ) (θ : ℕ → d → ℝ) (Q : ℕ → Finset (d → ℤ) → ℝ) : Prop where
  agrees : Tendsto (error bd x τ f L T θ Q) atTop (𝓝 0) ↔
    ∀ h, kernel g h ≠ 0 → exits bd τ L θ h 0
  cost : ∀ E : (d → ℤ) → ℝ, (∀ h, exits bd τ L θ h (E h)) →
    (∀ h, 0 ≤ E h) ∧ Summable (extra g E) ∧
    (∀ R, Tendsto (error bd x τ f L T θ Q) atTop (𝓝 R) → (∑' h, extra g E h) ≤ R) ∧
    (f = variance → Tendsto (error bd x τ f L T θ Q) atTop (𝓝 (∑' h, extra g E h)))

theorem result (hg : ContDiff ℝ ∞ (lift g)) (w : EdgeLaw.Laws mg bd P x τ)
    (t : Test f) (large : Tendsto L atTop atTop) (pos : ∀ i, 0 ≤ T i)
    (cool : Tendsto T atTop (𝓝 0)) (cell : ∀ i, θ i ∈ unitCell)
    (o : ∀ i, Observable (valid mg 0 (T i)) f (Q i)) :
    Result bd x τ f L T θ Q := by
  have v := (w.criterion zero_lt_one).sequence large pos cool cell
    (Q := fun i => SiteTrace.excess (valid mg 0 (T i)) (entropy 1)) (fun i => Or.inl rfl)
  have exact_cost (E : (d → ℤ) → ℝ) (e : ∀ h, exits bd τ L θ h (E h)) :
      f = variance → Tendsto (error bd x τ f L T θ Q) atTop (𝓝 (∑' h, extra g E h)) := by
    rintro rfl
    rw [number (mg := mg) x o]
    exact (v.cost E e).2.2.1
  rcases t with rfl|⟨α,hα,rfl⟩
  · refine ⟨?_,?_⟩
    · rw [number (mg := mg) x o]
      exact v.variance
    intro E e
    obtain ⟨n,s,_,_⟩ := v.cost E e
    exact ⟨n,s,fun _ r => (tendsto_nhds_unique (exact_cost E e rfl) r).le,exact_cost E e⟩
  · have u := (w.criterion hα).sequence large pos cool cell (Q := Q)
      (fun i => (CrystalTrace.entropy_iff (mg := mg) (μ := 0) hg (pos i) hα).mp (o i))
    refine ⟨?_,?_⟩
    · rw [renyi x hα]
      exact u.entropy
    intro E e
    obtain ⟨n,s,_,b⟩ := u.cost E e
    refine ⟨n,s,?_,exact_cost E e⟩
    rw [renyi x hα]
    exact b

#print axioms result

end Lattice.CrystalDefect
