module

public import Lattice.WarmMomentFourier
public import Lattice.Cooling

/-!
# Rapid Fourier decay of a smooth periodic occupation

Use a half-wave translation at every nonzero frequency. Its finite
differences detect that Fourier coefficient, while smoothness bounds
the increments at every order by an inverse power of the frequency.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol Lattice.Angular
open Lattice.Symbol
namespace Lattice.WarmMoment

variable {d : Type*} [Fintype d]

theorem rapid_decay {a : UnitAddTorus d → ℝ}
    (ha : Occupation a) (hs : ContDiff ℝ ∞ (a ∘ Angular.wrap)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : d → ℤ, ‖coeff a h‖ ≤ C*((1+‖Atoms.vec h‖)⁻¹)^n := by
  obtain ⟨C₀,c₀,H⟩ := derivative_bound hs n
  let C := max C₀ 1
  have c : 0 ≤ C := c₀.trans (le_max_left _ _)
  refine ⟨C,c,fun h => ?_⟩
  by_cases hh : h = 0
  · subst h
    have h0 : Atoms.vec (0 : d → ℤ) = 0 := by
      simp [Atoms.vec,Crystal.latticeCast]
      rfl
    have bound := norm_coeff_le (f := a) (C := 1) (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.bounds t).1]
      exact (ha.bounds t).2) 0
    simpa only [h0,norm_zero,add_zero,inv_one,one_pow,mul_one] using bound.trans (le_max_right C₀ 1)
  let v := halfWave h
  have bound (t : UnitAddTorus d) : ‖differences (torus v) n a t‖ ≤ C*‖v‖^n := by
    obtain ⟨x,_,e⟩ := representative t
    have j := norm_differences n (lifted_smooth hs) v
      (fun u => (H u).trans (le_max_left C₀ 1)) x
    have q := congrFun (differences_comp torus torus_add v n a) x
    rw [q,Function.comp_apply,e] at j
    exact j
  have b := norm_coeff_le bound h
  rw [coeff_differences ha.integral,show torus v = torus (halfWave h) from rfl,
    halfWave_char hh,norm_mul,norm_pow] at b
  have e : ‖(-1:ℂ)-1‖ = 2 := by
    rw [show (-1:ℂ)-1 = (↑(-2:ℝ):ℂ) by norm_num,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  have j : 1 ≤ ‖(-1:ℂ)-1‖^n := by rw [e]; exact one_le_pow₀ (by norm_num)
  have p := (le_mul_of_one_le_left (norm_nonneg (coeff a h)) j).trans b
  have hv : ‖v‖ ≤ (1+‖Atoms.vec h‖)⁻¹ := by
    change ‖halfWave h‖ ≤ _
    rw [halfWave_norm hh,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [norm_ge_one hh]
  exact p.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv n) c)

/-- A smooth periodic occupation has a finite first Fourier displacement moment. -/
theorem summable {a : UnitAddTorus d → ℝ}
    (ha : Occupation a) (hs : ContDiff ℝ ∞ (a ∘ Angular.wrap)) :
    Summable (fun h : d → ℤ => (1+‖Atoms.vec h‖)*‖coeff a h‖) := by
  let n := 2*Fintype.card d+1
  obtain ⟨C,c,H⟩ := rapid_decay ha hs n
  refine ((ColdCutoff.product_summable (d := d)).mul_left C).of_nonneg_of_le
    (fun _ => by positivity) (fun h => ?_)
  let X := 1+‖Atoms.vec h‖
  have xp : 0 < X := by dsimp [X]; positivity
  have hpow : (X⁻¹)^n = X^(-(2*(Fintype.card d:ℝ)+1)) := by
    rw [inv_pow,Real.rpow_neg xp.le]
    congr 1
    rw [← Real.rpow_natCast]
    congr 1
    simp [n]
  calc
    _ ≤ X*(C*(X⁻¹)^n) := mul_le_mul_of_nonneg_left (H h) xp.le
    _ = C*(X^(-(2*(Fintype.card d:ℝ)+1))*X) := by rw [hpow]; ring
    _ = C*X^(-(2*(Fintype.card d:ℝ))) := by
      rw [← Real.rpow_add_one (x := X) xp.ne']
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ColdCutoff.product_bound h) c

end Lattice.WarmMoment
