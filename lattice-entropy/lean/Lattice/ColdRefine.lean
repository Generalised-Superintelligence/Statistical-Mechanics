module

public import Lattice.ColdRefineGrid
public import Lattice.ColdSymbolRefine

/-!
# Exact fine- and coarse-sample mixed traces
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace Classical Pointwise
open Lattice.Crystal Lattice.Symbol Lattice.LatticeFourier Lattice.ConvexSample
namespace Lattice.ColdRefine

variable {d : Type*} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}

theorem weight_factor (b : d → ℝ) (p : 0 < r) (a : UnitAddTorus d → ℝ)
    (j k : ℕ) (hk : 1 ≤ k) :
    weight b p (ColdSymbol.factor b p a j k) = fun t => ColdSymbol.smoothed b p a j t ^ k := by
  funext t
  exact (ColdSymbol.smoothed_power b p a j k hk t).symm

theorem coarse_matrix (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (j k : ℕ) (hk : 1 ≤ k) (A : Finset (d → ℤ)) (θ : d → ℝ) :
    matrix (fun i : A => ColdPad.row b p θ i.val)
      (multiplier (ColdSymbol.factor_occupation b p ha j k)) =
      compression (coeff (fun t => ColdSymbol.smoothed b p a j t ^ k)) A := by
  rw [padded_matrix,weight_factor b p a j k hk]

theorem fine_matrix (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (j k : ℕ) (hk : 1 ≤ k) (bnd : Bornology.IsBounded D)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (θ : d → ℝ) (hθ : θ ∈ unitCell) :
    matrix (refinedRow b p bnd L hN θ hθ)
      (multiplier (ColdSymbol.factor_occupation b p ha j k)) =
      compression (coeff (fun t => ColdSymbol.refine b N (ColdSymbol.smoothed b p a j) t ^ k))
        (sites bnd ((N:ℝ)*L) θ) := by
  ext i q
  unfold compression
  rw [refined_entry,ColdSymbol.refine_coeff b N _ (ColdSymbol.smoothed_occupation b p ha j)
    hN k hk,weight_factor b p a j k hk,ColdGrid.cardinal,Complex.real_smul]
  push_cast
  rw [one_div]

/-- The Hilbert diagonal is absolutely summable, and its sum is the mixed
trace of the smoothed symbol's powers on the original finite sample. -/
theorem coarse_prod (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ}
    (ha : Occupation a) (j : ℕ) (A : Finset (d → ℤ)) (θ : d → ℝ)
    (as : List ℕ) (hne : as ≠ []) (hpos : ∀ k ∈ as, 1 ≤ k) :
    HasSum (fun i => ⟪basis d i,
      ((as.map fun k => multiplier (ColdSymbol.factor_occupation b p ha j k) *
        ColdPad.frame b p A θ).prod) (basis d i)⟫_ℂ)
      (Matrix.trace ((as.map fun k =>
        compression (coeff (fun t => ColdSymbol.smoothed b p a j t ^ k)) A).prod)) := by
  have h := mixed_trace_of_ne_nil (basis d) (fun i : A => ColdPad.row b p θ i.val)
    (as.map fun k => multiplier (ColdSymbol.factor_occupation b p ha j k))
    (by simpa using hne)
  unfold operatorProd matrixProd at h
  simp only [List.map_map,Function.comp_def,frame_eq] at h
  rw [List.map_congr_left (fun k hk => coarse_matrix b p ha j k (hpos k hk) A θ)] at h
  exact h

/-- The fine physical sample has exactly the mixed trace of the refined
padded operator on the common frequency Hilbert space. -/
theorem fine_prod (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ}
    (ha : Occupation a) (j : ℕ) (bnd : Bornology.IsBounded D)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (θ : d → ℝ) (hθ : θ ∈ unitCell)
    (as : List ℕ) (hne : as ≠ []) (hpos : ∀ k ∈ as, 1 ≤ k) :
    HasSum (fun i => ⟪basis d i,
      ((as.map fun k => multiplier (ColdSymbol.factor_occupation b p ha j k) *
        refined b p bnd L N θ).prod) (basis d i)⟫_ℂ)
      (Matrix.trace ((as.map fun k => compression
        (coeff (fun t => ColdSymbol.refine b N (ColdSymbol.smoothed b p a j) t ^ k))
        (sites bnd ((N:ℝ)*L) θ)).prod)) := by
  have h := mixed_trace_of_ne_nil (basis d) (refinedRow b p bnd L hN θ hθ)
    (as.map fun k => multiplier (ColdSymbol.factor_occupation b p ha j k))
    (by simpa using hne)
  unfold operatorProd matrixProd at h
  simp only [List.map_map,Function.comp_def,refined_frame] at h
  rw [List.map_congr_left (fun k hk => fine_matrix b p ha j k (hpos k hk) bnd L hN θ hθ)] at h
  exact h

end Lattice.ColdRefine
#print axioms Lattice.ColdRefine.coarse_prod
#print axioms Lattice.ColdRefine.fine_prod
