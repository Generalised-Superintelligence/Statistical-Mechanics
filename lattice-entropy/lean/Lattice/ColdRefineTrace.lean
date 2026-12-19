module

public import Lattice.ColdFrameSpectrum

/-!
# Mixed traces of products through one finite frame

Each operator on the ambient space induces a finite matrix in the
same (possibly redundant) family. Closing a nonempty product through
the frame gives the trace of the product of these matrices.
-/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate Classical
open Lattice.ColdFrame (frame synth synth_adjoint synth_apply synth_basis frame_factor)
namespace Lattice.ColdRefine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrix (w : ι → H) (A : H →L[ℂ] H) : Matrix ι ι ℂ :=
  fun i j => ⟪w i,A (w j)⟫_ℂ

def operatorProd (w : ι → H) (as : List (H →L[ℂ] H)) : H →L[ℂ] H :=
  (as.map (fun A => A * frame w)).prod

def matrixProd (w : ι → H) (as : List (H →L[ℂ] H)) : Matrix ι ι ℂ :=
  (as.map (matrix w)).prod

theorem matrix_action (w : ι → H) (A : H →L[ℂ] H) (x : EuclideanSpace ℂ ι) :
    adjoint (synth w) (A (synth w x)) = (matrix w A).toEuclideanLin x := by
  apply WithLp.ofLp_injective
  funext i
  rw [synth_adjoint,synth_apply,map_sum,inner_sum,Matrix.toLpLin_apply,WithLp.ofLp_toLp]
  change _ = ∑ j, matrix w A i j * x.ofLp j
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_right,matrix,mul_comm]

theorem prod_action (w : ι → H) (as : List (H →L[ℂ] H)) (x : H) :
    adjoint (synth w) (operatorProd w as x) =
      (matrixProd w as).toEuclideanLin (adjoint (synth w) x) := by
  induction as with
  | nil =>
    simp only [operatorProd,matrixProd,List.map_nil,List.prod_nil,
      Matrix.toLpLin_one,LinearMap.id_apply]
    rfl
  | cons A as ih =>
    change adjoint (synth w) (A (frame w (operatorProd w as x))) =
      (matrix w A * matrixProd w as).toEuclideanLin (adjoint (synth w) x)
    rw [frame_factor,ContinuousLinearMap.comp_apply,matrix_action,
      Matrix.toLpLin_mul 2 2 2,LinearMap.comp_apply,ih]

theorem matrix_entry (M : Matrix ι ι ℂ) (i j : ι) :
    (M.toEuclideanLin (EuclideanSpace.basisFun ι ℂ j)).ofLp i = M i j := by
  rw [Matrix.toLpLin_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single,
    WithLp.ofLp_toLp,WithLp.ofLp_toLp]
  change (M *ᵥ Pi.single j 1) i = M i j
  rw [Matrix.mulVec_single_one]
  rfl

variable {κ : Type*} (b : HilbertBasis κ ℂ H)

/-- A summable Hilbert-basis diagonal for every nonempty finite-frame
product, with precisely the same mixed trace as the finite matrices. -/
theorem mixed_trace (w : ι → H) (A : H →L[ℂ] H) (as : List (H →L[ℂ] H)) :
    HasSum (fun j => ⟪b j,operatorProd w (A::as) (b j)⟫_ℂ)
      (Matrix.trace (matrixProd w (A::as))) := by
  have h (i : ι) := b.hasSum_inner_mul_inner (adjoint (operatorProd w as) (w i)) (A (w i))
  have r := hasSum_sum (s := Finset.univ) (fun i _ => h i)
  have sum_eq : (∑ i, ⟪adjoint (operatorProd w as) (w i),A (w i)⟫_ℂ) =
      Matrix.trace (matrixProd w (A::as)) := by
    unfold matrixProd
    rw [List.map_cons,List.prod_cons,Matrix.trace_mul_comm]
    change _ = Matrix.trace (matrixProd w as * matrix w A)
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjoint_inner_left,← synth_adjoint w,prod_action]
    have eq : adjoint (synth w) (A (w i)) =
        (matrix w A).toEuclideanLin (EuclideanSpace.basisFun ι ℂ i) := by
      rw [← matrix_action,synth_basis]
    rw [eq,← LinearMap.comp_apply,← Matrix.toLpLin_mul 2 2 2,matrix_entry]
    rfl
  rw [← sum_eq]
  refine r.congr_fun fun j => ?_
  simp only [operatorProd,List.map_cons,List.prod_cons,mul_apply_eq_comp,frame,
    sum_apply,rankOne_apply,map_sum,map_smul,inner_sum,inner_smul_right,adjoint_inner_left]

theorem mixed_trace_of_ne_nil (w : ι → H) (as : List (H →L[ℂ] H)) (h : as ≠ []) :
    HasSum (fun j => ⟪b j,operatorProd w as (b j)⟫_ℂ)
      (Matrix.trace (matrixProd w as)) := by
  cases as with
  | nil => exact False.elim (h rfl)
  | cons A as => exact mixed_trace b w A as

theorem power_trace (w : ι → H) (A : H →L[ℂ] H) (k : ℕ) (hk : 0 < k) :
    HasSum (fun j => ⟪b j,((A * frame w)^k) (b j)⟫_ℂ)
      (Matrix.trace ((matrix w A)^k)) := by
  simpa [operatorProd,matrixProd,List.map_replicate,List.prod_replicate] using
    mixed_trace_of_ne_nil b w (List.replicate k A) (by simp [hk.ne'])

end Lattice.ColdRefine
#print axioms Lattice.ColdRefine.mixed_trace
#print axioms Lattice.ColdRefine.power_trace
