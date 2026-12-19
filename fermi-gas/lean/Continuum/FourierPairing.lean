module

public import Continuum.FermiSpectrum
public import Continuum.SpectralAction

/-!
# The symmetric Fourier pairing

With the same sign in both Fourier transforms, the transpose is
the conjugate of the adjoint. We work with L² classes throughout.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
open Continuum.FourierTrace
open Continuum.FermiSpectrum
namespace Continuum.FourierPairing

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable (d : volume D < ⊤) (g : volume Γ < ⊤)

theorem transposed (x : Space D) (y : Space D) :
    ⟪star x,y⟫_ℂ = ⟪star y,x⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star x,Lp.coeFn_star y] with i v w
  simp only [v,w,Pi.star_apply,RCLike.inner_apply,starRingEnd_apply,star_star,mul_comm]

theorem length (x : Space D) : ‖star x‖ = ‖x‖ := by
  have e : ‖star x‖^2 = ‖x‖^2 := by
    rw [← HilbertRows.square,← HilbertRows.square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star x] with i h
    simp [h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem reverse (x : Space D) :
    adjoint (transform g d) (star x) = star (transform d g x) := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr d.ne
  let _ : IsFiniteMeasure (volume.restrict Γ) := isFiniteMeasure_restrict.mpr g.ne
  rw [transform,KernelProduct.adjoint_eq]
  apply Lp.ext
  filter_upwards [apply_ae (volume.restrict D) (volume.restrict Γ) (KernelProduct.reverse FourierRows.bounded) (star x),
    Lp.coeFn_star (transform d g x),integral_form d g x] with p u v w
  rw [u,v,Pi.star_apply,w,← starRingEnd_apply,← integral_conj,pair]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star x] with z k
  simp only [k,Pi.star_apply,KernelProduct.flip,map_mul,starRingEnd_apply]
  rw [wave,wave,phase,phase,real_inner_comm]

def entry (x : Space D) (y : Space Γ) := ⟪star (transform d g x),y⟫_ℂ

theorem swap (x : Space D) (y : Space Γ) : entry d g x y = entry g d y x := by
  rw [entry,entry,transposed,← adjoint_inner_left,reverse]

theorem conjugate (t : ℝ) (x : Space D) :
    star ((t : ℂ) • x) = (t : ℂ) • star x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((t : ℂ) • x),Lp.coeFn_smul (t : ℂ) x,
    Lp.coeFn_smul (t : ℂ) (star x),Lp.coeFn_star x] with p a b c e
  simp only [a,c,Pi.star_apply,Pi.smul_apply,b,e,smul_eq_mul,← starRingEnd_apply,map_mul,
    Complex.conj_ofReal]

theorem intertwine (x : Space D) :
    FourierTrace.correlation g d (star (transform d g x)) =
      star (transform d g (FourierTrace.correlation d g x)) := by
  have u := reverse g d (star (transform d g x))
  rw [star_star] at u
  rw [FourierTrace.correlation,FourierTrace.correlation,comp_apply,comp_apply,
    u,← reverse d g (star _),star_star]

theorem level {t : ℝ} {x : Space D}
    (a : FourierTrace.correlation d g x = (t : ℂ) • x) :
    FourierTrace.correlation g d (star (transform d g x)) =
      (t : ℂ) • star (transform d g x) := by
  rw [intertwine,a,map_smul,conjugate]

theorem separate {t r : ℝ} {x : Space D} {y : Space Γ}
    (a : FourierTrace.correlation d g x = (t : ℂ) • x)
    (b : FourierTrace.correlation g d y = (r : ℂ) • y) (p : t ≠ r) :
    entry d g x y = 0 := by
  exact SpectralAction.orthogonal (symmetric g d) (level d g a) b p

end Continuum.FourierPairing
