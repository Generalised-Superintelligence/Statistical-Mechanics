module

public import Lattice.WarmCut
public import Lattice.SiteMaskLimit
public import Lattice.LayerSlopeStrong

/-!
# Strong convergence under lattice exhaustion

Any family of sets that eventually contains each individual site
has masks converging strongly to the identity. Compression and the
fixed finite-site split preserve this strong convergence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped Classical lp
namespace Lattice.WarmCut

open Lattice.SiteMask

universe u
variable {G : Type u} {α : Type*}

theorem mask_limit (U : α → Set G) (l : Filter α) (h : ∀ i, ∀ᶠ n in l, i∈U n) (x : Space G) :
    Tendsto (fun n => mask (U n) x) l (𝓝 x) := by
  have h' (i : G) : ∀ᶠ n in l, i∈U n ↔ i∈(Set.univ : Set G) := (h i).mono fun _ hi => by simp [hi]
  simpa only [mask_univ,one_apply_eq_self] using tendsto_mask U Set.univ l h' x

theorem trim_limit (U : α → Set G) (l : Filter α) (h : ∀ i, ∀ᶠ n in l, i∈U n)
    (X : Operator G) (x : Space G) : Tendsto (fun n => trim (U n) X x) l (𝓝 (X x)) := by
  have h₁ := X.continuous.continuousAt.tendsto.comp (mask_limit U l h x)
  have h₂ : ∀ y, Tendsto (fun n => mask (U n) y) l (𝓝 ((1 : Operator G) y)) := by
    intro y
    simpa only [one_apply_eq_self] using mask_limit U l h y
  have hh := Lattice.LayerSlope.apply_strong_limit (A := fun n => mask (U n)) (B := (1 : Operator G))
    h₁ h₂ (fun n => norm_mask_le (U n))
  simpa only [one_apply_eq_self,trim_apply,Function.comp_def] using hh

theorem fixed_trim_limit (U : α → Set G) (l : Filter α) (h : ∀ i, ∀ᶠ n in l, i∈U n)
    (V : Set G) (X : Operator G) (x : Space G) :
    Tendsto (fun n => trim V (trim (U n) X) x) l (𝓝 (trim V X x)) := by
  have ht := (mask V).continuous.continuousAt.tendsto.comp (trim_limit U l h X (mask V x))
  simpa only [trim_apply,Function.comp_def] using ht

theorem split_trim_limit (U : α → Set G) (l : Filter α) (h : ∀ i, ∀ᶠ n in l, i∈U n)
    (E : Finset G) (X : Operator G) (x : Space G) :
    Tendsto (fun n => splitAt E (trim (U n) X) x) l (𝓝 (splitAt E X x)) := by
  have h₁ := fixed_trim_limit U l h (E : Set G) X x
  have h₂ := fixed_trim_limit U l h (E : Set G)ᶜ X x
  simpa only [splitAt,add_apply] using h₁.add h₂

theorem finset_exhaustion (i : G) : ∀ᶠ S : Finset G in atTop, i∈S :=
  (eventually_ge_atTop ({i}:Finset G)).mono fun _ h => Finset.singleton_subset_iff.mp h

theorem mask_finset_limit (x : Space G) :
    Tendsto (fun S : Finset G => mask (S : Set G) x) atTop (𝓝 x) :=
  mask_limit (fun S : Finset G => (S : Set G)) atTop finset_exhaustion x

theorem trim_finset_limit (X : Operator G) (x : Space G) :
    Tendsto (fun S : Finset G => trim (S : Set G) X x) atTop (𝓝 (X x)) :=
  trim_limit (fun S : Finset G => (S : Set G)) atTop finset_exhaustion X x

theorem split_trim_finset_limit (E : Finset G) (X : Operator G) (x : Space G) :
    Tendsto (fun S : Finset G => splitAt E (trim (S : Set G) X) x) atTop (𝓝 (splitAt E X x)) :=
  split_trim_limit (fun S : Finset G => (S : Set G)) atTop finset_exhaustion E X x

end Lattice.WarmCut
