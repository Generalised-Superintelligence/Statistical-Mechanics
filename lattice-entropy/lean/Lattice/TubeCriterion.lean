module

public import Lattice.TubeCounting
public import Lattice.TubeExpansion

/-!
# The geometric variance criterion for smooth lattice cuts

Combine the uniform sampling control and strict zero-temperature
shift-average expansion to characterize exactly when the predicted
finite area term survives an arbitrary sequence of lattice shifts.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Lattice.VarianceArea Lattice.Momentum
open Lattice.Atoms Continuum.Directions Continuum.GeometricExpansion
namespace Lattice.TubeCriterion

variable {d : Type*} [Fintype d] [Nonempty d]
variable {D : Set (d → ℝ)} {S : Set (UnitAddTorus d)}

/-- For a bounded open smooth cut, a measurable Fermi sea with its
periodic projection and profile, and arbitrary lattice shifts at large
scales, the centered zero-temperature variance converges to its finite
geometric prediction exactly when all normalized displacement counts
on the squared Fourier support converge to their projected-normal
values. The finite measure of spatial normals is constructed in Lean. -/
theorem smooth_geometric_iff
    (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D))
    (m : MeasurableSet S) {K : ℝ} (hk : Continuum.ScaleSpectrum.Profile (atoms S) K)
    (τ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure τ]
    (proj : Projection (periodic S) τ)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) :
    ∃ σ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure σ ∧
      (Tendsto (fun n => areaInv d (L n) *
        varianceTrace (coeff (filled S)) (sites bnd (L n) (θ n)) -
        (leading τ σ * log (L n) + coefficient D S σ τ)) atTop (𝓝 0) ↔
       ∀ h, weight (coeff (filled S)) h ≠ 0 →
         Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
           atTop (𝓝 (width σ (vec h)))) := by
  obtain ⟨σ,fin,⟨M,model⟩,C,nn,meanError⟩ :=
    Lattice.TubeExpansion.smooth_averaged op bnd smooth m hk τ proj
  let _ : IsFiniteMeasure σ := fin
  have lossBound (x : EuclideanSpace ℝ d) :
      |Continuum.Dilation.loss volume (region D) x - width σ x| ≤ M * ‖x‖^2 := by
    have f : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
    have q := model.residue x
    rwa [Continuum.SpectralBody.deficit_eq (Atoms.opened op).measurableSet f] at q
  obtain ⟨H,hH⟩ := Lattice.TubeCounting.smooth_bound D op bnd smooth
  have criterion := Lattice.Amplification.variance_criterion
    (l := atTop) (fun n : ℕ => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bnd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bnd (L n)) (fun n => sampled bnd (L n))
    (coeff (filled S)) (hermitian _) (projection m).summable (projection m).tsum_eq
    (fun n => areaInv d (L n))
    (fun n => by unfold areaInv; positivity [zero_lt_one.trans_le (size n)]) θ
    (fun h => width σ (vec h))
    (fun n h => hH (L n) (size n) (θ n) (ht n) h)
    (Lattice.TubeCounting.continuum_ray D op σ M lossBound large)
  have eq (A : (d → ℝ) → Finset (d → ℤ)) :
      Surface.average (filled S) A = shiftMean (coeff (filled S)) A := by
    have e (B : Finset (d → ℤ)) : excess (filled S) B = varianceTrace (coeff (filled S)) B := by
      simp [excess,Lattice.Cooling.empty_bulk]
    simp only [Surface.average,e,shiftMean]
  have meanLimit : Tendsto (fun n => areaInv d (L n) * shiftMean (coeff (filled S)) (sites bnd (L n)) -
        (leading τ σ * log (L n) + coefficient D S σ τ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z : Tendsto (fun n => C / L n^(1/3:ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show 0 < (1/3:ℝ) by norm_num)).comp large
      have hc := h.const_mul C
      rw [mul_zero] at hc
      apply hc.congr'
      filter_upwards [Eventually.of_forall size] with n hn
      simp only [Function.comp_apply,Real.rpow_neg (show 0 ≤ L n from zero_le_one.trans hn),div_eq_mul_inv]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) z
    rw [Real.norm_eq_abs,← eq]
    exact meanError (L n) (size n)
  refine ⟨σ,fin,?_⟩
  constructor
  · intro residual
    have t := residual.sub meanLimit
    simp only [sub_sub_sub_cancel_right,← mul_sub,sub_self] at t
    exact criterion.mp t
  · intro counts
    have t := (criterion.mpr counts).add meanLimit
    simpa only [mul_sub,sub_add_sub_cancel,add_zero] using t

#print axioms smooth_geometric_iff

end Lattice.TubeCriterion
