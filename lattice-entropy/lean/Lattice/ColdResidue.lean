module

public import Lattice.ColdProjection

/-!
# Exact removal of the part independent of the sample shift
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
open Lattice.ColdRank
open Lattice.LatticeFourier (Torus basis)
open Lattice.Symbol
open UnitAddTorus
open Lattice.ColdCutoff (cutoff phase lifted)
open Lattice.ColdDecay (c)
open Continuum.Multipliers (Acts)
open Lattice.ColdPad
open Lattice.ColdProjection (proj)
open Lattice.ColdMatrix (select)
open Lattice.ConvexSample (sites)
namespace Lattice.ColdResidue

variable {d : Type*} [Fintype d] {r : ℝ}
variable (b : d → ℝ) (p : 0 < r) (A B : Finset (d → ℤ)) (t : d → ℝ)

/-- Use the same finite coordinate projection B for every shift. -/
def reference : Torus d →L[ℂ] Torus d :=
  proj B * (modulation b p 0 * (modulation b p 0).adjoint)

def link (h k : d → ℤ) : ℂ := c b p t h * conj (c b p t k)

def discrepancy (h k m : d → ℤ) : ℂ :=
  (if m ∈ A then link b p t h k else 0) -
  (if m+h ∈ B then link b p t h k else 0)

theorem link_bound {w : (d → ℤ) → ℝ} (h : ∀ i, ‖c b p t i‖ ≤ w i) (i j : d → ℤ) :
    ‖link b p t i j‖ ≤ w i * w j := by
  rw [link,norm_mul,RCLike.norm_conj]
  exact mul_le_mul (h i) (h j) (norm_nonneg _) ((norm_nonneg _).trans (h _))

theorem entry_bound {w : (d → ℤ) → ℝ} (h : ∀ i, ‖c b p t i‖ ≤ w i) (i j m : d → ℤ) :
    ‖discrepancy b p A B t i j m‖ ≤ w i * w j := by
  apply le_trans _ (link_bound b p t h i j)
  unfold discrepancy
  split_ifs <;> simp

theorem sample (i j : d → ℤ) :
    HasSum (fun m => if m ∈ A then link b p t (i-m) (j-m) else 0)
      ⟪basis d i,frame b p A t (basis d j)⟫_ℂ := by
  have e : ⟪basis d i,frame b p A t (basis d j)⟫_ℂ =
      ∑ m ∈ A, link b p t (i-m) (j-m) := by
    simp only [frame,sum_apply,rankOne_apply,inner_sum,inner_smul_right,link,
      ← ColdPad.fourier,inner_conj_symm]
    apply sum_congr rfl
    intro m _
    exact mul_comm _ _
  rw [e]
  convert
    (hasSum_sum_of_ne_finset_zero (s:=A)
      (f:=fun m => if m ∈ A then link b p t (i-m) (j-m) else 0)
      (by intro m hm; rw [ite_eq_right hm])) using 1
  exact sum_congr rfl (fun m hm => (ite_eq_left hm).symm)
  infer_instance

theorem common (i j : d → ℤ) :
    HasSum (fun m => if m+(i-m) ∈ B then link b p t (i-m) (j-m) else 0)
      ⟪basis d i,reference b p B (basis d j)⟫_ℂ := by
  simp only [reference,mul_apply_eq_comp,ColdProjection.proj_inner,add_sub_cancel]
  by_cases h : i ∈ B
  · simp only [ite_eq_left h]
    exact full_sum b p t i j
  simp [h]

theorem residue (V : (d → ℤ) → Finset (d → ℤ))
    (a : ∀ h m, m ∉ V h → (m ∈ A ↔ m+h ∈ B))
    (s : Summable fun z => ‖select V (discrepancy b p A B t) z‖) :
    frame b p A t - reference b p B = matrix (basis d) (select V (discrepancy b p A B t)) := by
  have k (h j m) (g : m ∉ V h) : discrepancy b p A B t h j m = 0 := by
    simp [discrepancy,a h m g]
  apply ColdProjection.ext
  intro i j
  rw [sub_apply,inner_sub_right,ColdMatrix.entry _ _ k s]
  exact ((sample b p A t i j).sub (common b p B t i j)).tsum_eq.symm

#print axioms residue

end Lattice.ColdResidue
