module

public import Lattice.CrossPolyVarianceDefect

/-! Absolute sampling discrepancy from the Fourier envelope and polyhedral geometry. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Sampling
open Lattice.TubeCounting (point cellDiameter)
open Lattice.SamplingPoly Lattice.Surface Lattice.Symbol
open Continuum.Directions Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.WarmComparison
open Lattice.TubeAbsolute (gaussianTail gaussianTail_range gaussianTail_lower tailUnit tailUnit_pos)
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
  {τ : Measure (Sphere (E d))} [IsFiniteMeasure τ] {M L K H Q : ℝ}

theorem all_discrepancy (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    (model : Models (angular (region D)) τ M) :
    ∃ Q H : ℝ, 0 ≤ Q ∧ 0 ≤ H ∧ ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ h : d → ℤ,
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤ H ∧
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤
        Q/L^(1/5:ℝ)+(H/tailUnit)*gaussianTail (L^(1/5:ℝ)) (vec h) := by
  obtain ⟨H,hH,B⟩ := flat_bound D op bnd flat
  obtain ⟨J,hJ,Jb⟩ := uniform_long_defect D op bnd flat regular
  let Q := H+3*M+J*(3+cellDiameter d)^2
  have hQ : 0 ≤ Q := by unfold Q; positivity [model.nonneg]
  refine ⟨Q,H,hQ,hH,?_⟩
  intro L p θ hθ h
  have tp : 0 < L^(1/5:ℝ) := by positivity
  have g := gaussianTail_range (L^(1/5:ℝ)) (vec h)
  refine ⟨B L p θ hθ h,?_⟩
  by_cases short : ‖vec h‖ ≤ L^(1/5:ℝ)
  · exact (short_discrepancy_of_bound D op bnd τ model hH hJ p θ h
      (B L p θ hθ) (fun m hm => Jb h m L p hm θ hθ) short).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hH tailUnit_pos.le) g.1))
  · have hg := gaussianTail_lower tp (le_of_not_ge short)
    have est : H ≤ (H/tailUnit)*gaussianTail (L^(1/5:ℝ)) (vec h) := by
      calc
        _ = H/tailUnit*tailUnit := by field_simp [tailUnit_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity [tailUnit_pos])
    exact (B L p θ hθ h).trans (est.trans (le_add_of_nonneg_left (by positivity)))

/-- The full normalized variance discrepancy is controlled at every shift
with constants independent of the occupation. -/
theorem aggregate_absolute (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (Hpos : 0 ≤ H) (Qpos : 0 ≤ Q) (p : 1 ≤ L)
    (ha : Occupation a) (env : Envelope (spectrum a) K) {θ : d → ℝ}
    (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤ H ∧
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤
        Q/L^(1/5:ℝ)+(H/tailUnit)*gaussianTail (L^(1/5:ℝ)) (vec h)) :
    |areaInv d L * (excess a (sites bnd L θ) - Surface.average a (sites bnd L))| ≤
      (Q+(H/tailUnit)*linearCost (E d) K)/L^(1/5:ℝ) := by
  let t := L^(1/5:ℝ)
  let w := weight (coeff a)
  let Df := crossingDefect (L • D) (sites bnd L θ) (areaInv d L)
  let g := fun h : d → ℤ => gaussianTail t (vec h)
  have tp : 0 < t := by unfold t; positivity
  have sq : Summable w := (parseval ha).summable
  have wp (h : d → ℤ) : 0 ≤ w h := Complex.normSq_nonneg _
  have summableD : Summable fun h => ‖w h * Df h‖ := by
    refine (sq.mul_right H).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp h)]
    exact mul_le_mul_of_nonneg_left (sampleBound h).1 (wp h)
  have summableG : Summable fun h => w h * g h := by
    refine sq.of_norm_bounded ?_
    intro h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp h),
      abs_of_nonneg (gaussianTail_range t (vec h)).1]
    exact mul_le_of_le_one_right (wp h) (gaussianTail_range t (vec h)).2
  have normbound : ∀ h, ‖w h * Df h‖ ≤ Q/t*w h + H/tailUnit*(w h*g h) := by
    intro h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp h)]
    have est := mul_le_mul_of_nonneg_left (sampleBound h).2 (wp h)
    exact est.trans_eq (by unfold t w g; ring)
  have pos := zero_lt_one.trans_le p
  rw [Surface.discrepancy (L • D) (op.smul₀ pos.ne').measurableSet
    (bnd.smul₀ L).measure_lt_top (sites bnd L) (sampled bnd L) ha]
  change |∑' h, w h * Df h| ≤ _
  rw [← Real.norm_eq_abs]
  have sR : Summable fun h => Q/t*w h + H/tailUnit*(w h*g h) :=
    (sq.mul_left _).add (summableG.mul_left _)
  refine (norm_tsum_le_tsum_norm summableD).trans ((summableD.tsum_le_tsum normbound sR).trans ?_)
  rw [Summable.tsum_add (sq.mul_left _) (summableG.mul_left _),tsum_mul_left,tsum_mul_left]
  let _ : IsFiniteMeasure (spectrum a) := Atoms.finite ha
  have heatEq : (∑' h, w h * g h) = Continuum.HeatTransfer.tail (spectrum a) t⁻¹ := by
    unfold Continuum.HeatTransfer.tail
    have cont : Continuous (gaussianTail (d := d) t) := by
      unfold gaussianTail Continuum.Cosine.heat
      fun_prop
    have bounded (x : EuclideanSpace ℝ d) : |gaussianTail t x| ≤ 1 := by
      rw [abs_of_nonneg (gaussianTail_range t x).1]
      exact (gaussianTail_range t x).2
    exact (Atoms.evaluate ha cont bounded).symm
  have tail := Continuum.WarmComparison.control env t⁻¹ (inv_nonneg.mpr tp.le)
  rw [heatEq]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Lattice.CrossVariance.total_weight_le ha) (by positivity))
    (mul_le_mul_of_nonneg_left tail (div_nonneg Hpos tailUnit_pos.le))).trans_eq ?_
  unfold t
  ring

theorem uniform_sampling (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    (model : Models (angular (region D)) τ M) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell,
      ∀ a : UnitAddTorus d → ℝ, Occupation a → Envelope (spectrum a) K →
      |areaInv d L*(excess a (sites bnd L θ)-Surface.average a (sites bnd L))| ≤ C/L^(1/5:ℝ) := by
  obtain ⟨Q,H,hQ,hH,B⟩ := all_discrepancy op bnd flat regular model
  let C := Q+(H/tailUnit)*linearCost (E d) K
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro L p θ hθ a ha env
  exact (aggregate_absolute op bnd hH hQ p ha env (B L p θ hθ)).trans
    (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.uniform_sampling
