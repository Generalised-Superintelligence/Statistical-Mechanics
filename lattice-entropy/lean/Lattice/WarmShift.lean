module

public import Lattice.VarianceArea
public import Continuum.ReferenceMoment

/-!
# Sampling cost uniform over temperature and sample shift

The occupation can vary with sample size. Only its total squared
mass and its mean square increment bound enter the constant.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular Lattice.Wrapped Lattice.Momentum
open Continuum.Directions Continuum.GeometricExpansion
open Continuum.WarmComparison Continuum.ReferenceMoment Continuum.ThermalPair
namespace Lattice.WarmShift

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
variable {σ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure σ]
  {ρ : Measure (EuclideanSpace ℝ d)} [IsFiniteMeasure ρ] {K M R : ℝ}

variable (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
include cv op ne

theorem growth (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a : UnitAddTorus d → ℝ, Occupation a →
      Envelope (spectrum a) K →
      areaInv d R * Surface.average a (sites bnd R) ≤ C * R^(2/3:ℝ) := by
  let ν := angular (region D)
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ : IsFiniteMeasure ν := spectral (Atoms.opened op).measurableSet f
  obtain ⟨M,k⟩ := Continuum.ConvexSpectrum.profile (Atoms.convex cv) (Atoms.opened op) f
    (Atoms.nonempty ne)
  let A := |Continuum.LogControl.rate ν M *
    linearCost (EuclideanSpace ℝ d) K| / log 2
  let B := Continuum.LogControl.base ν K
  refine ⟨UniformVariance.allowance A B 0,by unfold UniformVariance.allowance; positivity,
    fun R p a ha u => ?_⟩
  let _ := Atoms.finite ha
  rw [average_eq op bnd ha (zero_lt_one.trans_le p)]
  have v := Continuum.LogControl.growth k u p
  have w := UniformVariance.growth (C := 0) le_rfl p
    (show |A*log R+B-(A*log R+B)| ≤ 0 / R^(1/3:ℝ) by simp)
  refine (le_abs_self _).trans (v.trans (le_trans (le_of_eq ?_) w))
  change B + log R / log 2 * |Continuum.LogControl.rate ν M *
    linearCost (EuclideanSpace ℝ d) K| = _
  unfold A
  ring

theorem sampling (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ a : UnitAddTorus d → ℝ, Occupation a →
      Envelope (spectrum a) K → ∀ θ ∈ unitCell,
      |areaInv d R * excess a (sites bnd R θ) -
       areaInv d R * Surface.average a (sites bnd R)| ≤ C / R^(1/3:ℝ) := by
  obtain ⟨B,pb,upper⟩ := growth cv op bnd ne K
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,p,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let U := 2^Fintype.card d / b
  have l : 0 < U := by unfold U; positivity
  refine ⟨U*B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_id.atTop_mul_const p).eventually_gt_atTop 1] with R u g
  intro a ha m θ ht
  have v := zero_lt_one.trans_le u
  have e := Relative.variance_error (cv.smul R) (op.smul₀ v.ne') (bnd.smul₀ R)
    (u := (R*b)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ g)
    (c := R • x) (by rw [inv_inv]; exact scale_ball v ball)
    ht (sampled bnd R) ha
  have j : 0 < areaInv d R := by unfold areaInv; positivity
  rw [← mul_sub,abs_mul,abs_of_pos j]
  refine (mul_le_mul_of_nonneg_left e j.le).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (upper R u a ha m)
    (show 0 ≤ U/R by positivity)).trans_eq ?_)
  · apply le_of_eq
    unfold U
    field_simp
  rw [eq_div_iff (by positivity),mul_assoc, mul_assoc,← rpow_add v,
    show (2/3:ℝ)+1/3=1 by norm_num,rpow_one]
  field_simp

end Lattice.WarmShift
