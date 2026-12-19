module

public import Lattice.LocalIncrement

/-!
# A temperature-independent Lipschitz estimate in occupation space

Every cosine deficit of a torus occupation is half its squared
translation increment. The increments differ by at most twice the
L¹ distance of two occupations, uniformly in the displacement.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol Lattice.Angular
open Lattice.Symbol Lattice.Atoms Lattice.Angular Lattice.LocalIncrement
open Continuum.Cosine
namespace Lattice.CrossCooling

variable {d : Type*} [Fintype d] {a b : UnitAddTorus d → ℝ}

theorem sq_difference {x y u v : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    |(x-y)^2-(u-v)^2| ≤ 2*(|x-u| + |y-v|) := by
  have e : (x-y)^2-(u-v)^2 = ((x-y)-(u-v))*((x-y)+(u-v)) := by ring
  have s : |(x-y)+(u-v)| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2,hu.1,hu.2,hv.1,hv.2],
    by linarith [hx.1,hx.2,hy.1,hy.2,hu.1,hu.2,hv.1,hv.2]⟩
  have t : |(x-y)-(u-v)| ≤ |x-u| + |y-v| := by
    rw [show (x-y)-(u-v)=(x-u)-(y-v) by ring]
    exact abs_sub ..
  rw [e,abs_mul]
  calc
    _ ≤ |(x-y)-(u-v)| * 2 := mul_le_mul_of_nonneg_left s (abs_nonneg _)
    _ ≤ _ := by rw [mul_comm _ (2:ℝ)]; exact mul_le_mul_of_nonneg_left t (by norm_num)

theorem square_increment_integrable (ha : Occupation a) (y : EuclideanSpace ℝ d) :
    Integrable (fun t => (a t - a (t+rotate y))^2) := by
  refine Continuum.Cosine.bounded
    ((ha.meas.sub (Angular.valid ha (rotate y)).meas).pow_const 2) (K:=1) fun t => ?_
  rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [(ha.bounds t).1,(ha.bounds (t+rotate y)).2],
     by linarith [(ha.bounds t).2,(ha.bounds (t+rotate y)).1]⟩)

theorem deficit_difference (ha : Occupation a) (hb : Occupation b) (y : EuclideanSpace ℝ d) :
    |deficit (spectrum a) y - deficit (spectrum b) y| ≤ 2*(∫ t, |a t-b t|) := by
  have i₁ := square_increment_integrable ha y
  have i₂ := square_increment_integrable hb y
  let D := fun t => |a t-b t|
  have hD : Integrable D := (ha.integral.sub hb.integral).abs
  have hD' : Integrable (fun t => D (t+rotate y)) :=
    ((Angular.valid ha (rotate y)).integral.sub (Angular.valid hb (rotate y)).integral).abs
  rw [LocalIncrement.identity ha,LocalIncrement.identity hb,increment,increment,
    ← sub_div,← integral_sub i₁ i₂,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ)),
    div_le_iff₀ (by norm_num : 0<(2:ℝ))]
  calc
    _ ≤ ∫ t, |(a t-a (t+rotate y))^2-(b t-b (t+rotate y))^2| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun t =>
          (a t-a (t+rotate y))^2-(b t-b (t+rotate y))^2) (μ := volume))
    _ ≤ ∫ t, 2*(D t+D (t+rotate y)) :=
      integral_mono (i₁.sub i₂).abs ((hD.add hD').const_mul 2)
        (fun t => sq_difference (ha.bounds t) (ha.bounds (t+rotate y))
          (hb.bounds t) (hb.bounds (t+rotate y)))
    _ = _ := by
      rw [integral_const_mul,integral_add hD hD',integral_add_right_eq_self D (rotate y)]
      dsimp [D]
      ring

#print axioms deficit_difference

end Lattice.CrossCooling
