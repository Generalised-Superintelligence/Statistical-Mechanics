module

public import Lattice.WarmLinkStrong
public import Lattice.WarmCut
public import Lattice.SiteMaskLimit

/-! Passing the relative polynomial trace to an exhausting lattice sample. -/

@[expose] public section
noncomputable section
open Filter Topology Set ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace BigOperators Polynomial lp
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)
open Lattice.SiteMask Lattice.WarmCut Lattice.WarmTrace
namespace Lattice.WarmLink

universe u
variable {G : Type u}

theorem mask_tendsto {α : Type*} {l : Filter α} (U : α → Finset G)
    (hU : ∀ i, ∀ᶠ n in l, i ∈ U n) (x : Space G) :
    Tendsto (fun n => mask (U n : Set G) x) l (𝓝 ((1:Operator G) x)) := by
  have h (i : G) : ∀ᶠ n in l, i ∈ (U n : Set G) ↔ i ∈ (Set.univ : Set G) := by
    simpa only [Finset.mem_coe,Set.mem_univ,iff_true] using hU i
  simpa only [mask_univ] using tendsto_mask (fun n => (U n : Set G)) Set.univ l h x

theorem trim_tendsto {α : Type*} {l : Filter α} (U : α → Finset G)
    (hU : ∀ i, ∀ᶠ n in l, i ∈ U n) (X : Operator G) (x : Space G) :
    Tendsto (fun n => trim (U n : Set G) X x) l (𝓝 (X x)) := by
  have h : ∀ y : Space G, Tendsto (fun n => mask (U n : Set G) y) l (𝓝 ((1:Operator G) y)) :=
    mask_tendsto U hU
  have hx := h x
  have e : (1:Operator G) x = x := one_apply_eq_self _
  rw [e] at hx
  have f : Tendsto (fun n => X (mask (U n : Set G) x)) l (𝓝 (X x)) :=
    X.continuous.continuousAt.tendsto.comp hx
  have t := LayerSlope.apply_strong_limit f h (fun n => norm_mask_le (U n : Set G))
  have e' : (1:Operator G) (X x) = X x := one_apply_eq_self _
  rw [e'] at t
  exact t

theorem split_trim_tendsto {α : Type*} {l : Filter α} (U : α → Finset G)
    (hU : ∀ i, ∀ᶠ n in l, i ∈ U n) (E : Finset G) (X : Operator G) (x : Space G) :
    Tendsto (fun n => splitAt E (trim (U n : Set G) X) x) l (𝓝 (splitAt E X x)) := by
  simpa only [split_trim] using trim_tendsto U hU (splitAt E X) x

/-- Exhausting the lattice preserves the relative trace of every real
polynomial of the split and original contraction. -/
theorem polynomial_tendsto_filter {α : Type*} {l : Filter α}
    (E : Finset G) (X : Operator G) (U : α → Finset G)
    (hU : ∀ i, ∀ᶠ n in l, i ∈ U n) (hX : ‖X‖ ≤ 1)
    {M : ℝ} (hD : Cost (splitAt E X-X) 1 M)
    (q : ℝ[X]) {F : Weight (Space G)} {Fn : α → Weight (Space G)}
    (hF : Represents (Polynomial.aeval (splitAt E X) q-Polynomial.aeval X q) F)
    (hFn : ∀ n, Represents (Polynomial.aeval (splitAt E (trim (U n : Set G) X)) q-
      Polynomial.aeval (trim (U n : Set G) X) q) (Fn n)) :
    Tendsto (fun n => Fn n 1) l (𝓝 (F 1)) := by
  exact polynomial_tendsto_of_strong hD
    (fun n => split_trim_difference E (U n : Set G) X)
    (fun n => split_bound E _ (trim_bound _ X hX))
    (fun n => trim_bound _ X hX)
    (fun n => norm_mask_le (U n : Set G))
    (split_trim_tendsto U hU E X) (trim_tendsto U hU X) (mask_tendsto U hU)
    q hF hFn

theorem polynomial_tendsto
    (E : Finset G) (X : Operator G) (U : ℕ → Finset G)
    (hU : ∀ i, ∀ᶠ n in atTop, i ∈ U n) (hX : ‖X‖ ≤ 1)
    {M : ℝ} (hD : Cost (splitAt E X-X) 1 M)
    (q : ℝ[X]) {F : Weight (Space G)} {Fn : ℕ → Weight (Space G)}
    (hF : Represents (Polynomial.aeval (splitAt E X) q-Polynomial.aeval X q) F)
    (hFn : ∀ n, Represents (Polynomial.aeval (splitAt E (trim (U n : Set G) X)) q-
      Polynomial.aeval (trim (U n : Set G) X) q) (Fn n)) :
    Tendsto (fun n => Fn n 1) atTop (𝓝 (F 1)) :=
  polynomial_tendsto_filter E X U hU hX hD q hF hFn

#print axioms polynomial_tendsto

end Lattice.WarmLink
