module

public import Lattice.RootSlices

/-!
# Local order independence by sweeping a threshold through the weights
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
namespace Lattice.RootWeights

variable {d : Type*} [Fintype d] [LinearOrder d]
  {q : Finset (d → ℤ) → ℝ} (r : Rule q)

def SmoothOn (w : (d → ℤ) → ℝ) (V N : Finset (d → ℤ)) (δ : ℝ) :=
  ∀ m ∈ V, ∀ h ∈ N, m+h ∈ V → w m - w (m+h) ≤ δ

theorem sweep {ε : ℝ} (he : 0 < ε) :
    ∃ N : Finset (d → ℤ), ∀ (V : Finset (d → ℤ)) (w : (d → ℤ) → ℝ),
      SmoothOn w V N ε → ∀ (A : Finset (d → ℤ)) (t : ℝ) (φ : (d → ℤ) →+ ℝ),
        let W := V.filter fun m => t < w m
        ∀ m ∈ W, |score r φ A V V m - score r φ A V W m| ≤
          ε + band (w m-ε) (w m) (2*r.K) t := by
  obtain ⟨N,u⟩ := r.stable ε he
  refine ⟨N,?_⟩
  intro V w smooth A t φ W m hm
  obtain ⟨mv,lt⟩ := Finset.mem_filter.mp hm
  by_cases h : w m-ε ≤ t
  · rw [band,indicator_of_mem (show t ∈ Ico (w m-ε) (w m) from ⟨h,lt⟩)]
    unfold score
    exact (abs_sub _ _).trans (by
      have p := bounded r φ (view m A) (view m V) (view m V)
      have z := bounded r φ (view m A) (view m V) (view m W)
      linarith)
  rw [band,indicator_of_notMem (show t ∉ Ico (w m-ε) (w m) from fun a => h a.1),add_zero]
  unfold score charge
  split
  · apply u
    intro i hi
    have agree : i ∈ view m V ↔ i ∈ view m W := by
      change m+i ∈ V ↔ m+i ∈ V.filter (fun j => t < w j)
      rw [Finset.mem_filter]
      exact ⟨fun a => ⟨a,by linarith [smooth m mv i hi a]⟩,And.left⟩
    simp only [before,mem_ofPred_eq,agree]
  · simpa using he.le

theorem weighted {ε : ℝ} (he : 0 < ε) :
    ∃ N : Finset (d → ℤ), ∀ (V : Finset (d → ℤ)) (w : (d → ℤ) → ℝ),
      (∀ m ∈ V, w m ∈ Icc (0:ℝ) 1) → SmoothOn w V N ε →
      ∀ (A : Finset (d → ℤ)) (φ ψ : (d → ℤ) →+ ℝ),
      |∑ m ∈ V, w m * (score r φ A V V m - score r ψ A V V m)| ≤
        V.card * (2*ε+ε*(4*r.K)) := by
  obtain ⟨N,s⟩ := sweep r he
  refine ⟨N,?_⟩
  intro V w hw smooth A φ ψ
  refine estimate V w _ hw (by positivity) (by have := r.k0; positivity) he.le ?_
  intro t _
  let W := V.filter fun m => t < w m
  have sub : W ⊆ V := Finset.filter_subset _ _
  have cancel : ∑ m ∈ W, (score r φ A V W m - score r ψ A V W m) = 0 := by
    rw [Finset.sum_sub_distrib,partial_sum r φ A V W sub,partial_sum r ψ A V W sub,sub_self]
  rw [← sub_zero (∑ m ∈ W, _),← cancel,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg sub ?_))
  · refine Finset.sum_le_sum ?_
    intro m hm
    have x := s V w smooth A t φ m hm
    have y := s V w smooth A t ψ m hm
    rw [show score r φ A V V m - score r ψ A V V m -
      (score r φ A V W m - score r ψ A V W m) =
      score r φ A V V m - score r φ A V W m -
      (score r ψ A V V m - score r ψ A V W m) from by ring]
    refine (abs_sub _ _).trans ?_
    simp only [band,indicator] at x y ⊢
    split_ifs at x y ⊢ <;> linarith
  · intro m _ _
    exact add_nonneg (by positivity) (indicator_nonneg
      (fun _ _ => mul_nonneg (by norm_num) r.k0) _)

#print axioms weighted

end Lattice.RootWeights
