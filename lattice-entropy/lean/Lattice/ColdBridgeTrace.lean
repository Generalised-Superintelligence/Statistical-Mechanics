module

public import Lattice.ColdBridgeMean
public import Lattice.ColdTelescope
public import Lattice.ColdRefine

/-! The padded operator and its fine-grid refinement have the corresponding
finite-matrix cumulant traces. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology UnitAddTorus
open Continuum.BlockRotation Lattice.ColdCumulant
open Lattice.Symbol Lattice.Atoms Lattice.Rescale Lattice.Crystal Lattice.ConvexSample
open Lattice.ColdTelescope Lattice.LatticeFourier
namespace Lattice.ColdBridge

variable {d ι : Type*} [Fintype d] [Fintype ι] {D : Set (d → ℝ)}
  {a : UnitAddTorus d → ℝ} {r : ℝ}

def factorOp (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ) (k : ℕ) :
    Torus d →L[ℂ] Torus d :=
  multiplier (ColdSymbol.factor_occupation b p ha j k)

def operatorCumulant (ι : Type*) [Fintype ι] (M : ℕ → (Torus d →L[ℂ] Torus d))
    (R : Torus d →L[ℂ] Torus d) : ℂ :=
  ∑ l ∈ partitions (Finset.univ : Finset ι), (coefficient l:ℂ) *
    tr (word M R (l.map fun b => b.card))

def operatorDifference (ι : Type*) [Fintype ι] (M : ℕ → (Torus d →L[ℂ] Torus d))
    (R R' : Torus d →L[ℂ] Torus d) : ℂ :=
  ∑ l ∈ partitions (Finset.univ : Finset ι), (coefficient l:ℂ) *
    (tr (word M R (l.map fun b => b.card)) - tr (word M R' (l.map fun b => b.card)))

theorem operatorDifference_eq (M : ℕ → (Torus d →L[ℂ] Torus d))
    (R R' : Torus d →L[ℂ] Torus d) :
    operatorDifference ι M R R' = operatorCumulant ι M R - operatorCumulant ι M R' := by
  simp only [operatorDifference,operatorCumulant,mul_sub,Finset.sum_sub_distrib]

theorem partition_blocks {l : List (Finset ι)} (hl : l ∈ partitions (Finset.univ : Finset ι))
    (hι : 0 < Fintype.card ι) :
    (l.map fun b => b.card) ≠ [] ∧ ∀ k ∈ l.map (fun b => b.card), 1 ≤ k := by
  obtain ⟨i,_⟩ := Finset.card_pos.mp (show 0 < (Finset.univ : Finset ι).card by simpa using hι)
  have hx := ((member _ _).mp hl).2.2 i (Finset.mem_univ i)
  refine ⟨?_,?_⟩
  · intro h
    have e : l = [] := List.map_eq_nil_iff.mp h
    simp [e] at hx
  · intro k hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr (((member _ _).mp hl).2.1 b hb).1)

theorem coarse_eq (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (A : Finset (d → ℤ)) (θ : d → ℝ) (hι : 0 < Fintype.card ι) :
    operatorCumulant ι (factorOp b p ha j) (ColdPad.frame b p A θ) =
      matrixCumulant ι (ColdSymbol.smoothed b p a j) A := by
  unfold operatorCumulant matrixCumulant
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hne,hpos⟩ := partition_blocks hl hι
  have h := tr_of_hasSum (ColdRefine.coarse_prod b p ha j A θ _ hne hpos)
  rw [show tr (word (factorOp b p ha j) (ColdPad.frame b p A θ) (l.map fun b => b.card)) =
      Matrix.trace ((l.map fun c => compression (coeff (fun t => ColdSymbol.smoothed b p a j t ^ c.card)) A).prod) by
        simpa only [word,factorOp,List.map_map,Function.comp_def] using h]

theorem fine_eq (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (bnd : Bornology.IsBounded D) (L : ℝ) {N : ℕ} (hN : 0 < N)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (hι : 0 < Fintype.card ι) :
    operatorCumulant ι (factorOp b p ha j) (ColdRefine.refined b p bnd L N θ) =
      matrixCumulant ι (ColdSymbol.refine b N (ColdSymbol.smoothed b p a j)) (sites bnd ((N:ℝ)*L) θ) := by
  unfold operatorCumulant matrixCumulant
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hne,hpos⟩ := partition_blocks hl hι
  have h := tr_of_hasSum (ColdRefine.fine_prod b p ha j bnd L hN θ hθ _ hne hpos)
  rw [show tr (word (factorOp b p ha j) (ColdRefine.refined b p bnd L N θ) (l.map fun b => b.card)) =
      Matrix.trace ((l.map fun c => compression
        (coeff (fun t => ColdSymbol.refine b N (ColdSymbol.smoothed b p a j) t ^ c.card))
        (sites bnd ((N:ℝ)*L) θ)).prod) by
        simpa only [word,factorOp,List.map_map,Function.comp_def] using h]

theorem difference_eq (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (bnd : Bornology.IsBounded D) (L : ℝ) {N : ℕ} (hN : 0 < N)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (hι : 0 < Fintype.card ι) :
    operatorDifference ι (factorOp b p ha j) (ColdPad.frame b p (sites bnd L θ) θ)
      (ColdRefine.refined b p bnd L N θ) =
      matrixCumulant ι (ColdSymbol.smoothed b p a j) (sites bnd L θ) -
      matrixCumulant ι (ColdSymbol.refine b N (ColdSymbol.smoothed b p a j)) (sites bnd ((N:ℝ)*L) θ) := by
  rw [operatorDifference_eq,coarse_eq b p ha j _ θ hι,fine_eq b p ha j bnd L hN θ hθ hι]

theorem coarse_finite (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (A : Finset (d → ℤ)) (θ : d → ℝ) {l : List (Finset ι)}
    (hl : l ∈ partitions (Finset.univ : Finset ι)) (hι : 0 < Fintype.card ι) :
    ColdTelescope.Finite (word (factorOp b p ha j) (ColdPad.frame b p A θ) (l.map fun b => b.card)) := by
  obtain ⟨hne,hpos⟩ := partition_blocks hl hι
  exact finite_of_hasSum (ColdRefine.coarse_prod b p ha j A θ _ hne hpos)

theorem fine_finite (b : d → ℝ) (p : 0 < r) (ha : Occupation a) (j : ℕ)
    (bnd : Bornology.IsBounded D) (L : ℝ) {N : ℕ} (hN : 0 < N)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) {l : List (Finset ι)}
    (hl : l ∈ partitions (Finset.univ : Finset ι)) (hι : 0 < Fintype.card ι) :
    ColdTelescope.Finite (word (factorOp b p ha j) (ColdRefine.refined b p bnd L N θ) (l.map fun b => b.card)) := by
  obtain ⟨hne,hpos⟩ := partition_blocks hl hι
  exact finite_of_hasSum (ColdRefine.fine_prod b p ha j bnd L hN θ hθ _ hne hpos)

#print axioms difference_eq
#print axioms coarse_finite
#print axioms fine_finite

end Lattice.ColdBridge
