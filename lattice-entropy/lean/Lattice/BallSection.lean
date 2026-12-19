module

public import Lattice.CapFourier
public import Continuum.SectionCoordinates

/-!
# One-dimensional Fourier transforms of round Fermi seas
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped Classical Pointwise FourierTransform Real
open Continuum.SectionCoordinates (Plane split preserves pythagoras first)
open Lattice.CapFold (cap)
open Lattice.CapFourier (profile)
namespace Lattice.BallSection

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} {R : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem align (dim : Module.finrank ℝ E = n+1) {v : E} (h : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ E, b 0 = v := by
  let e := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  refine ⟨e.map (ℝ ∙ (e 0 - v))ᗮ.reflection,?_⟩
  rw [OrthonormalBasis.map_apply]
  exact Submodule.reflection_sub ((e.norm_eq_one 0).trans h.symm)

def mass (n : ℕ) : ℝ := volume.real (ball (0 : Plane n) 1)

theorem positive (n : ℕ) : 0 < mass n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0:Plane n) zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem cross_section (p : 0 < n) (R t : ℝ) :
    volume.real (ball (0 : Plane n) (Real.sqrt (R^2-t^2))) = mass n * cap n R t := by
  let _ : NeZero n := ⟨p.ne'⟩
  rw [measureReal_def,Measure.addHaar_ball _ _ (Real.sqrt_nonneg _),
    show Module.finrank ℝ (Plane n) = n from finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact mul_comm _ _

omit [FiniteDimensional ℝ E] in
theorem slice (b : OrthonormalBasis (Fin (n+1)) ℝ E) (a : 0 < R)
    (t : ℝ) (y : Plane n) :
    (split b).symm (t,y) ∈ ball (0:E) R ↔ y ∈ ball 0 (Real.sqrt (R^2-t^2)) := by
  have k := pythagoras b ((split b).symm (t,y))
  rw [MeasurableEquiv.apply_symm_apply] at k
  simp only at k
  rw [mem_ball,mem_ball,dist_zero_right,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
  constructor <;> intro u <;> nlinarith [norm_nonneg ((split b).symm (t,y))]

def wave (v : E) (j : ℤ) (x : E) :=
  Complex.exp (↑(-2 * π * inner ℝ v x * j) * Complex.I)

/-- Splitting along the frequency axis avoids any formula for the
zeros of Bessel functions. -/
theorem marginal (p : 0 < n) (a : 0 < R) (dim : Module.finrank ℝ E = n+1)
    {v : E} (h : ‖v‖ = 1) (j : ℤ) :
    (∫ x in ball (0:E) R, wave v j x) = (mass n : ℂ) * 𝓕 (profile n R) j := by
  obtain ⟨b,hb⟩ := align dim h
  let D := ball (0:E) R
  let f := D.indicator (wave v j)
  have m : MeasurableSet D := measurableSet_ball
  have c : Continuous (wave v j) := by unfold wave; fun_prop
  have k : Integrable f := (integrable_indicator_iff m).mpr
    ((c.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
  have w := (preserves b).symm
  have e := (w.integrable_comp_emb (split b).symm.measurableEmbedding).mpr k
  change Integrable (fun z : ℝ × Plane n => f ((split b).symm z)) (volume.prod volume) at e
  rw [← integral_indicator m,← w.integral_comp' f]
  refine (integral_prod _ e).trans ?_
  rw [Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  let C := Complex.exp (↑(-2 * π * t * j) * Complex.I)
  let B := ball (0 : Plane n) (Real.sqrt (R^2-t^2))
  have eq (y : Plane n) : f ((split b).symm (t,y)) = B.indicator (fun _ => C) y := by
    have first_coord : inner ℝ v ((split b).symm (t,y)) = t := by
      rw [← hb,← first,MeasurableEquiv.apply_symm_apply]
    simp only [f,D,B,indicator,slice b a,wave,first_coord,C]
  simp_rw [eq]
  unfold B
  rw [integral_indicator measurableSet_ball,setIntegral_const,cross_section p,
    Complex.real_smul,Complex.ofReal_mul,smul_eq_mul,profile]
  unfold C
  ring

#print axioms marginal

end Lattice.BallSection
