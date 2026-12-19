module

public import Lattice.ColdRefineGrid
public import Lattice.ColdTightEnvelope
public import Lattice.ColdTightAlgebra
public import Lattice.ColdProjection
public import Mathlib.Analysis.Convex.Combination

/-!
# Uniform Fourier localization under refinement
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier Lattice.Symbol
open Lattice.ConvexSample (sites)
open Lattice.ColdTight
open Lattice.ColdProjection (proj)
open Lattice.ColdPad
open Lattice.Atoms (region)
namespace Lattice.ColdLocal

variable {d : Type*} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}
variable (b : d → ℝ) (p : 0 < r)

def shifts : Set (Op d) := modulation b p '' unitCell

def reverse : Set (Op d) := (fun t => adjoint (modulation b p t)) '' unitCell

theorem forward : Tight (shifts b p) := by
  obtain ⟨w,a,g,_⟩ := ColdDecay.uniform b p zero_lt_one
  refine tight_envelope _ ?_ w a.1 (ColdDecay.ordinary a zero_lt_one le_rfl) ?_
  · rintro _ ⟨t,_,rfl⟩
    exact norm_bound b p t
  rintro _ ⟨t,ht,rfl⟩ i j
  change ‖⟪basis d i,row b p t j⟫_ℂ‖ ≤ _
  rw [ColdPad.fourier]
  exact g t ht _

theorem backward : Tight (reverse b p) := by
  obtain ⟨w,a,g,_⟩ := ColdDecay.uniform b p zero_lt_one
  have s : Summable (fun k => w (-k)) :=
    (Equiv.neg (d → ℤ)).summable_iff.mpr (ColdDecay.ordinary a zero_lt_one le_rfl)
  refine tight_envelope _ ?_ _ (fun _ => a.1 _) s ?_
  · rintro _ ⟨t,_,rfl⟩
    rw [adjoint.norm_map]
    exact norm_bound b p t
  rintro _ ⟨t,ht,rfl⟩ i j
  rw [adjoint_inner_right,norm_inner_symm,neg_sub]
  change ‖⟪basis d j,row b p t i⟫_ℂ‖ ≤ _
  rw [ColdPad.fourier]
  exact g t ht _

theorem projections : Tight (Set.range (proj (d:=d))) := by
  apply tight_diag
  · rintro _ ⟨A,rfl⟩
    exact ColdProjection.proj_bound A
  rintro _ ⟨A,rfl⟩ j
  refine ⟨if j ∈ A then 1 else 0,?_⟩
  simp only [ColdProjection.proj,sum_apply,rankOne_apply,orthonormal_iff_ite.mp (basis d).orthonormal,
    ite_smul,one_smul,zero_smul,Finset.sum_ite_eq']

def family := convexHull ℝ (productFamily
    (productFamily (shifts b p) (Set.range proj)) (reverse b p))

theorem tight : Tight (family b p) :=
  tight_convexHull (tight_product (tight_product (forward b p) projections) (backward b p))

theorem frame_mem (A : Finset (d → ℤ)) {t : d → ℝ} (ht : t ∈ unitCell) :
    frame b p A t ∈ family b p := by
  rw [ColdProjection.factor]
  exact subset_convexHull ℝ _ ⟨_,⟨_,⟨t,ht,rfl⟩,_,⟨A,rfl⟩,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩

theorem grid_mem (bnd : Bornology.IsBounded D) (L : ℝ) {N : ℕ} (n : 0 < N)
    {t : d → ℝ} (ht : t ∈ unitCell) : ColdRefine.refined b p bnd L N t ∈ family b p := by
  let R := d → Fin N
  have hp : 0 < (Fintype.card R:ℝ) := by
    unfold R
    rw [ColdGrid.cardinal]
    positivity
  let A := fun v : R => frame b p (sites bnd L (ColdGrid.offset v t)) (ColdGrid.offset v t)
  have s : (∑ v : R, (Fintype.card R:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  have e := (convex_convexHull ℝ _).sum_mem (z:=A)
    (fun _ _ => inv_nonneg.mpr hp.le) s (fun v _ =>
      frame_mem b p (sites bnd L (ColdGrid.offset v t)) (ColdGrid.offset_mem n v ht))
  rw [← Finset.smul_sum] at e
  unfold ColdRefine.refined
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
  exact e

#print axioms grid_mem

end Lattice.ColdLocal
