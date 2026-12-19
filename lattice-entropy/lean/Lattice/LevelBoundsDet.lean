module

public import Lattice.LevelBoundsJacobian

/-! Smoothness of the determinant of the derivative on the exchange band. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical ContDiff
open Lattice.LevelBand
namespace Lattice.LevelBounds

theorem contDiff_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ∞ω) :
    ContDiff ℝ n (fun A : V →L[ℝ] V => A.det) := by
  let b := Module.finBasis ℝ V
  change ContDiff ℝ n (fun A : V →L[ℝ] V => A.toLinearMap.det)
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  rw [show (fun A : V →L[ℝ] V => LinearMap.toMatrix b b A.toLinearMap (σ i) i) =
      (fun A : V →L[ℝ] V => (b.coord (σ i)).toContinuousLinearMap (A (b i))) by
        funext A; rw [LinearMap.toMatrix_apply]; rfl]
  exact ((b.coord (σ i)).toContinuousLinearMap.contDiff).comp
    ((contDiff_id : ContDiff ℝ n (id : (V →L[ℝ] V) → (V →L[ℝ] V))).clm_apply contDiff_const)

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ}
  {H : (E d × ℝ) → (E d × ℝ)}

def signedJacobian (H : (E d × ℝ) → (E d × ℝ)) (p : E d × ℝ) : ℝ :=
    (fderiv ℝ H p).det

theorem signedJacobian_contDiffAt (h : Swap f ε H) {p : E d × ℝ}
    (hp : p ∈ band f (2*ε)) : ContDiffAt ℝ ∞ (signedJacobian H) p := by
  exact (contDiff_det ∞).contDiffAt.comp p ((h.smooth p hp).fderiv_right (by simp))

#print axioms signedJacobian_contDiffAt

end Lattice.LevelBounds
