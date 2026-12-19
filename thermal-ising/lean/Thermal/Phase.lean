module

public import Thermal.WeakLimit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Ordered pure phases from estimates before the volume limit

The finite laws need only obey the correct flip identity at each fixed
site eventually. This allows constraints near the boundary and a moving
exchange. All estimates are made before taking a subsequence. In
particular the same limiting law retains the whole error profile.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Thermal.Specification Thermal.Pure Thermal.Mixing Thermal.KernelMixing Thermal.WeakLimit
namespace Thermal.Phase

variable {I : Type} [DecidableEq I]

/-- R specifies pairs of sites identified by the required symmetries. -/
structure Ordered (P : Pair I) (β : ℝ) (q : Config I) (ε : ℝ) (R : I → I → Prop)
    (μ : Law I) : Prop where
  pure : IsPure P β μ
  pin : ∀ i, errorAt q i μ ≤ ε
  correlations : ∀ i, Summable (fun j => |cov μ (spin i) (spin j)|)
  symmetry : ∀ i j, R i j → means μ (spin i) = means μ (spin j)

/-- The bounds permit errors tending to zero for each fixed test.
The envelope W is independent of the test and the volume. -/
structure Estimates (q : Config I) (ε : ℝ) (R : I → I → Prop) (W : Kernel I)
    (ν : ℕ → Law I) : Prop where
  pin : ∀ i, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, errorAt q i (ν n) ≤ ε + δ
  covariance : ∀ (S T : Finset I) (f g : Test I), LocalOn S f → LocalOn T g → Disjoint S T →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, |cov (ν n) f g| ≤ ‖f‖ * ‖g‖ * cost W S T + δ
  symmetry : ∀ i j, R i j →
    Tendsto (fun n => means (ν n) (spin i) - means (ν n) (spin j)) atTop (𝓝 0)

variable [Countable I] {P : ℝ → Pair I} {β ε t : ℝ} {u : ℕ → ℝ}
  {q : Config I} {R : I → I → Prop} {W : Kernel I} {ν : ℕ → Law I} {μ : Law I}

omit [DecidableEq I] in
theorem kernel_limit (est : Estimates q ε R W ν)
    {φ : ℕ → ℕ} (seq : StrictMono φ) (limit : Tendsto (ν ∘ φ) atTop (𝓝 μ)) :
    Controlled W μ := by
  intro S T f g hf hg dis
  apply le_of_forall_pos_le_add
  intro δ hδ
  exact le_of_tendsto (((continuous_cov f g).tendsto μ).comp limit).abs
    (seq.tendsto_atTop.eventually (est.covariance S T f g hf hg dis δ hδ))

theorem ordered_limit (aff : Affine P) (hu : Tendsto u atTop (𝓝 t))
    (balance : ∀ i, ∀ᶠ n in atTop, balanced (P (u n)) β i (ν n))
    (est : Estimates q ε R W ν)
    {φ : ℕ → ℕ} (seq : StrictMono φ) (limit : Tendsto (ν ∘ φ) atTop (𝓝 μ)) :
    Ordered (P t) β q ε R μ := by
  have tau := seq.tendsto_atTop
  have gibbs := gibbs_limit aff limit (hu.comp tau) (fun i => tau.eventually (balance i))
  have kernel := kernel_limit est seq limit
  refine ⟨pure_of_kernel gibbs kernel,?_,spin_summable kernel,?_⟩
  · intro i
    apply le_of_forall_pos_le_add
    intro δ pos
    exact le_of_tendsto (((continuous_mean (continuous_mismatch q i)).tendsto μ).comp limit)
      (tau.eventually (est.pin i δ pos))
  · intro i j h
    have test (k : I) : Tendsto (fun n => means (ν (φ n)) (spin k)) atTop
        (𝓝 (means μ (spin k))) := ((continuous_mean (spin k).continuous).tendsto μ).comp limit
    exact sub_eq_zero.mp
      (tendsto_nhds_unique ((test i).sub (test j)) ((est.symmetry i j h).comp tau))

theorem exists_ordered (aff : Affine P) (hu : Tendsto u atTop (𝓝 t))
    (balance : ∀ i, ∀ᶠ n in atTop, balanced (P (u n)) β i (ν n))
    (est : Estimates q ε R W ν) :
    ∃ μ : Law I, Ordered (P t) β q ε R μ ∧ Controlled W μ := by
  obtain ⟨μ,φ,seq,limit⟩ := CompactSpace.tendsto_subseq ν
  exact ⟨μ,ordered_limit aff hu balance est seq limit,kernel_limit est seq limit⟩

/-- For ordinary boxes the balance hypothesis disappears completely. -/
theorem pinned_boxes (aff : Affine P) (hu : Tendsto u atTop (𝓝 t))
    (B : ℕ → Finset I) (exhaust : ∀ i, ∀ᶠ n in atTop, i ∈ B n)
    (est : Estimates q ε R W (fun n => finiteLaw (P (u n)) β (B n) q)) :
    ∃ μ : Law I, Ordered (P t) β q ε R μ ∧ Controlled W μ :=
  exists_ordered aff hu (fun i => (exhaust i).mono fun _ hi => finite_balanced _ β q hi) est

theorem distinct {P₁ P₂ : Pair I} {β₁ β₂ δ : ℝ} {r : Config I} {D : I → I → Prop}
    {ρ : Law I} (first : Ordered P₁ β₁ q ε R μ) (second : Ordered P₂ β₂ r δ D ρ)
    (small : ε + δ < 1) (diff : q ≠ r) : μ ≠ ρ := by
  rintro rfl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  exact small.not_ge ((error_complement hi μ).symm.le.trans
    (add_le_add (first.pin i) (second.pin i)))

end Thermal.Phase
