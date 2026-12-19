module

public import Lattice.ColdRefineMeanRank

/-!
# Uniform mixed-trace control by the refined mean

The estimate is obtained on finite basis diagonals first. The two trace
sums may then be passed to the limit without any separate trace
assumption for bare operator contexts.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier (Torus basis)
open Lattice.ColdTelescope (Operator tr Finite word contexts)
namespace Lattice.ColdRefine

universe u
variable {d : Type u} [Fintype d]

private theorem context_partial_bound {K : ℝ} (Q : Finset (d → ℤ))
    (D : Operator (Torus d)) (C : List (Operator (Torus d) × Operator (Torus d)))
    (h : ∀ p ∈ C, ‖partialDiag Q p.1 p.2 D‖ ≤ K) :
    ‖((C.map fun p => partialDiag Q p.1 p.2 D).sum)‖ ≤ C.length * K := by
  induction C with
  | nil => simp
  | cons p C ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ‖partialDiag Q p.1 p.2 D‖ + ‖(C.map fun p => partialDiag Q p.1 p.2 D).sum‖ :=
        norm_add_le _ _
      _ ≤ K + C.length * K := add_le_add (h _ List.mem_cons_self)
        (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
      _ = _ := by ring

/-- A uniform rank-mass bound on pairwise differences of the family
implies a trace-word bound between any member and its mean. -/
theorem mean_word_bound (F : (d → ℝ) → Operator (Torus d))
    (hF : IntegrableOn F unitCell volume) {K : ℝ}
    (h : ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      ∃ (I : Type u) (x y : I → d → ℤ) (c : I → ℂ),
        Summable (fun i => ‖c i‖) ∧ (∑' i, ‖c i‖) ≤ K ∧
        HasSum (fun i => c i • rankOne ℂ (basis d (x i)) (basis d (y i))) (F θ-F φ))
    (M : ℕ → Operator (Torus d)) (hM : ∀ k, ‖M k‖ ≤ 1) (l : List ℕ)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (hA : ‖F θ‖ ≤ 1)
    (hB : ‖∫ φ in unitCell, F φ‖ ≤ 1)
    (sA : Finite (word M (F θ) l)) (sB : Finite (word M (∫ φ in unitCell, F φ) l)) :
    ‖tr (word M (F θ) l) - tr (word M (∫ φ in unitCell, F φ) l)‖ ≤ l.length * K := by
  let A := F θ
  let B := ∫ φ in unitCell, F φ
  let C := contexts M A B l
  change ‖tr (word M A l)-tr (word M B l)‖ ≤ _
  have hp (Q : Finset (d → ℤ)) :
      ‖partialDiag Q 1 1 (word M A l-word M B l)‖ ≤ l.length * K := by
    have eq : partialDiag Q 1 1 (word M A l-word M B l) =
        (C.map fun p => partialDiag Q p.1 p.2 (A-B)).sum := by
      rw [ColdTelescope.word_difference,← show C = contexts M A B l from rfl,
        map_list_sum,List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_def,partial_apply,one_mul,mul_one]
    rw [eq,← ColdTelescope.contexts_length M A B l]
    apply context_partial_bound Q (A-B) C
    intro p hp
    have hc := ColdTelescope.contexts_contract M hM hA hB l p hp
    exact partial_mean_bound F hF h θ hθ Q hc.1 hc.2
  have s1 : HasSum (fun j => ⟪basis d j,word M A l (basis d j)⟫_ℂ)
      (tr (word M A l)) := (show Summable _ from sA).hasSum
  have s2 : HasSum (fun j => ⟪basis d j,word M B l (basis d j)⟫_ℂ)
      (tr (word M B l)) := (show Summable _ from sB).hasSum
  have hs := s1.sub s2
  change Tendsto (fun Q : Finset (d → ℤ) => ∑ j ∈ Q,
    (⟪basis d j,word M A l (basis d j)⟫_ℂ-⟪basis d j,word M B l (basis d j)⟫_ℂ))
      atTop (𝓝 (tr (word M A l)-tr (word M B l))) at hs
  have lim : Tendsto (fun Q : Finset (d → ℤ) =>
      partialDiag Q 1 1 (word M A l-word M B l))
      atTop (𝓝 (tr (word M A l)-tr (word M B l))) := by
    simpa only [partial_apply,one_mul,mul_one,sub_apply,inner_sub_right] using hs
  exact le_of_tendsto lim.norm (Eventually.of_forall hp)

variable {r : ℝ} {D : Set (d → ℝ)}

/-- Area-normalized refined mean estimate with the rate inherited from
the pairwise rank-mass bound. -/
theorem refined_word_bound (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (op : IsOpen D) (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (L : ℝ) (hL : 1 ≤ L) {N : ℕ} (hN : 0 < N) {M₀ : ℝ}
    (h : ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      ∃ (I : Type u) (x y : I → d → ℤ) (c : I → ℂ),
        Summable (fun i => ‖c i‖) ∧ areaInv d L * (∑' i, ‖c i‖) ≤ M₀/N ∧
        HasSum (fun i => c i • rankOne ℂ (basis d (x i)) (basis d (y i)))
          (refined b p bnd L N θ - refined b p bnd L N φ))
    (M : ℕ → Operator (Torus d)) (hM : ∀ k, ‖M k‖ ≤ 1) (l : List ℕ)
    (θ : d → ℝ) (hθ : θ ∈ unitCell)
    (sA : Finite (word M (refined b p bnd L N θ) l))
    (sB : Finite (word M (ColdAverage.mean b p bnd L) l)) :
    areaInv d L * ‖tr (word M (refined b p bnd L N θ) l) -
      tr (word M (ColdAverage.mean b p bnd L) l)‖ ≤ l.length * (M₀/N) := by
  have area : 0 < areaInv d L := by
    unfold areaInv
    have : 0 < L := zero_lt_one.trans_le hL
    positivity
  let F := refined b p bnd L N
  have hi := refined_integrable b p bnd op smooth L hL hN
  have hm := refined_mean b p bnd op smooth L hL hN
  have h' : ∀ u ∈ unitCell, ∀ v ∈ unitCell,
      ∃ (I : Type u) (x y : I → d → ℤ) (c : I → ℂ),
        Summable (fun i => ‖c i‖) ∧ (∑' i, ‖c i‖) ≤ (M₀/N) / areaInv d L ∧
        HasSum (fun i => c i • rankOne ℂ (basis d (x i)) (basis d (y i))) (F u-F v) := by
    intro u hu v hv
    obtain ⟨I,x,y,c,hc,hk,hs⟩ := h u hu v hv
    refine ⟨I,x,y,c,hc,(le_div_iff₀ area).mpr ?_,hs⟩
    rwa [mul_comm]
  have hB : ‖∫ φ in unitCell, F φ‖ ≤ 1 := by
    rw [show (∫ φ in unitCell, F φ) = ColdAverage.mean b p bnd L from hm]
    exact ColdAverage.norm_mean b p bnd
  have sB' : Finite (word M (∫ φ in unitCell, F φ) l) := by
    rw [show (∫ φ in unitCell, F φ) = ColdAverage.mean b p bnd L from hm]
    exact sB
  have e := mean_word_bound F hi h' M hM l θ hθ
    (refined_contract b p bnd L hN θ) hB sA sB'
  rw [show (∫ φ in unitCell, F φ) = ColdAverage.mean b p bnd L from hm] at e
  refine (mul_le_mul_of_nonneg_left e area.le).trans ?_
  apply le_of_eq
  field_simp

end Lattice.ColdRefine
#print axioms Lattice.ColdRefine.refined_word_bound
