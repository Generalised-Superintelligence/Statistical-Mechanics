module

public import Lattice.TiedLayer
public import Lattice.InsertionLimit

/-! Limit of the increment from a finite set of tied-height sites. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.OrderCost
namespace Lattice.ChargeLimit

variable {d : Type*} [Fintype d] [LinearOrder d]

/-- Telescope over the new sites while leaving the old mask unchanged. -/
theorem batch_telescope (q : Finset (d → ℤ) → ℝ) (φ : (d → ℤ) →+ ℝ)
    (A E : Finset (d → ℤ)) :
    q (A ∪ E) - q A = ∑ x ∈ E, cost q (A ∪ past (key φ) E x) x := by
  have h := telescope (fun C => q (A ∪ C)) (injective φ) E
  rw [union_empty] at h
  rw [h]
  apply sum_congr rfl
  intro x _
  unfold cost
  simp only [union_insert]

omit [LinearOrder d] [Fintype d] in
theorem stable_tendsto {γ : Set (d → ℤ) → ℝ} (hγ : Stable γ)
    {B : ℕ → Set (d → ℤ)} {P : Set (d → ℤ)}
    (hB : ∀ i, ∀ᶠ n in atTop, i ∈ B n ↔ i ∈ P) :
    Tendsto (fun n => γ (B n)) atTop (𝓝 (γ P)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N,hN⟩ := hγ (ε/2) (by positivity)
  filter_upwards [(Finset.eventually_all N).mpr (fun i _ => hB i)] with n hn
  rw [Real.dist_eq]
  exact (hN _ _ hn).trans_lt (by linarith)

/-- The rooted pattern before the insertion of a tied site consists of the
strictly lower half-space and the previously inserted tied sites. -/
theorem pattern {φ : (d → ℤ) →+ ℝ} {c : ℝ} {A : ℕ → Finset (d → ℤ)}
    (m : InsertionLimit.Matches A {x | φ x < c}) (E : Finset (d → ℤ))
    {x : d → ℤ} (hx : φ x = c) (i : d → ℤ) :
    ∀ᶠ n in atTop, i ∈ view x (A n ∪ past (key φ) E x) ↔
      i ∈ TiedLayer.background φ E x := by
  filter_upwards [m (x+i)] with n hn
  simp only [view,TiedLayer.background,Set.mem_union,Set.mem_ofPred_eq,mem_union] at *
  rw [hn,map_add,hx,add_lt_iff_neg_left]

theorem charge_tendsto {q : Finset (d → ℤ) → ℝ} (r : Rule q)
    {φ : (d → ℤ) →+ ℝ} {c : ℝ} {A : ℕ → Finset (d → ℤ)}
    (m : InsertionLimit.Matches A {x | φ x < c}) (E : Finset (d → ℤ))
    (level : ∀ x ∈ E, φ x = c) (dis : ∀ n, Disjoint (A n) E) :
    Tendsto (fun n => q (A n ∪ E)-q (A n)) atTop (𝓝 (TiedLayer.charge r.γ φ E)) := by
  have eq : (fun n => q (A n ∪ E)-q (A n)) =
      (fun n => ∑ x ∈ E, cost q (A n ∪ past (key φ) E x) x) :=
    funext (fun n => batch_telescope q φ (A n) E)
  rw [eq,TiedLayer.charge]
  apply tendsto_finsetSum
  intro x hx
  have hA (n : ℕ) : x ∉ A n ∪ past (key φ) E x :=
    fun h => (mem_union.mp h).elim
      (fun hxA => Finset.disjoint_left.mp (dis n) hxA hx)
      (outside _ _ _)
  simp only [r.finite _ _ (hA _)]
  exact stable_tendsto r.stable (pattern m E (level x hx))

#print axioms charge_tendsto

end Lattice.ChargeLimit
