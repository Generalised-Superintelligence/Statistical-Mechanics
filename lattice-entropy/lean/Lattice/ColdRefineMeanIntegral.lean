module

public import Lattice.ColdRefine
public import Lattice.ColdGridIntegral
public import Lattice.ColdAverage

/-!
# Exact mean of the refined sample operators
-/

@[expose] public section
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.LatticeFourier (Torus)
namespace Lattice.ColdRefine

variable {d : Type*} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}

theorem sample_integrable (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (op : IsOpen D) (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (L : ℝ) (hL : 1 ≤ L) :
    IntegrableOn (ColdSurface.sample b p bnd L) unitCell volume := by
  obtain ⟨C,_,hC⟩ := ColdSurface.covers bnd smooth
  obtain ⟨V,hV⟩ := hC L hL
  exact ColdAverage.integrable b p bnd op (zero_lt_one.trans_le hL) hV

theorem refined_integrable (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (op : IsOpen D) (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (L : ℝ) (hL : 1 ≤ L) {N : ℕ} (hN : 0 < N) :
    IntegrableOn (refined b p bnd L N) unitCell volume := by
  have h := sample_integrable b p bnd op smooth L hL
  change IntegrableOn (fun θ => (Fintype.card (d → Fin N):ℂ)⁻¹ •
    ∑ v : d → Fin N, ColdSurface.sample b p bnd L (ColdGrid.offset v θ)) unitCell volume
  exact (integrable_finsetSum Finset.univ fun v _ => ColdGrid.integrable_offset hN v h).smul ((Fintype.card (d → Fin N):ℂ)⁻¹)

theorem refined_mean (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (op : IsOpen D) (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    (L : ℝ) (hL : 1 ≤ L) {N : ℕ} (hN : 0 < N) :
    (∫ θ in unitCell, refined b p bnd L N θ) = ColdAverage.mean b p bnd L := by
  have h := sample_integrable b p bnd op smooth L hL
  change (∫ θ in unitCell, (Fintype.card (d → Fin N):ℂ)⁻¹ •
    ∑ v : d → Fin N, ColdSurface.sample b p bnd L (ColdGrid.offset v θ)) =
      ∫ θ in unitCell, ColdSurface.sample b p bnd L θ
  rw [integral_smul,integral_finsetSum Finset.univ (fun v _ => ColdGrid.integrable_offset hN v h),
    ColdGrid.integral_disintegration hN h,ColdGrid.cardinal]
  rw [Nat.cast_pow,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_inv,
    Complex.coe_smul]
  rfl

theorem refined_contract (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (θ : d → ℝ) :
    ‖refined b p bnd L N θ‖ ≤ 1 := by
  have hp : (0:ℝ) < Fintype.card (d → Fin N) := by
    rw [ColdGrid.cardinal]
    positivity
  rw [refined,norm_smul,norm_inv,Complex.norm_natCast]
  have h := norm_sum_le_of_le (s := Finset.univ)
    (fun (v : d → Fin N) (_ : v ∈ Finset.univ) =>
      ColdProjection.frame_bound b p (sites bnd L (ColdGrid.offset v θ)) (ColdGrid.offset v θ))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  calc
    _ ≤ (Fintype.card (d → Fin N):ℝ)⁻¹ * Fintype.card (d → Fin N) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := inv_mul_cancel₀ hp.ne'

end Lattice.ColdRefine
#print axioms Lattice.ColdRefine.refined_mean
#print axioms Lattice.ColdRefine.refined_contract
