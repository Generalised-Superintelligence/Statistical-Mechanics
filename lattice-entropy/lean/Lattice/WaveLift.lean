module

public import Lattice.WaveThermal
public import Lattice.LevelChart

/-!
# Control of energy increments on the flat torus
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical ContDiff Lattice.Angular
open Lattice.Angular (wrap)
open Lattice.WaveMoments (Mixed)
open Lattice.WaveThermal (Profile)
open Lattice.LevelChart (lift)
namespace Lattice.WaveLift

variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ} {K : ℝ}

def short (h : UnitAddTorus d) : d → ℝ := Wrapped.lift (fun _ => -(1/2)) h

omit [Fintype d] in
theorem project (h : UnitAddTorus d) : wrap (short h) = h :=
  (measurableEquivPiIoc (fun _ : d => -(1/2))).symm_apply_apply h

omit [Fintype d] in
theorem entry (h : UnitAddTorus d) (i : d) : |short h i| ≤ 1/2 := by
  have t : short h i ∈ Ioc (-(1/2)) (-(1/2)+1) :=
    (measurableEquivPiIoc (fun _ : d => -(1/2)) h).2 i
  exact abs_le.mpr ⟨t.1.le,by linarith [t.2]⟩

theorem size (h : UnitAddTorus d) : ‖short h‖ ≤ ‖h‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr
  intro i
  have j : ((short h i : ℝ) : UnitAddCircle) = h i := congrFun (project h) i
  have t := (AddCircle.norm_coe_eq_abs_iff 1 (x:=short h i) one_ne_zero).mpr
    (by rw [abs_one];exact entry h i)
  rw [Real.norm_eq_abs,← t,j]
  exact norm_le_pi_norm _ _

theorem small {x : d → ℝ} (h : ‖x‖ ≤ 1/2) : ‖wrap x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  have t := norm_le_pi_norm x i
  change ‖((x i:ℝ):UnitAddCircle)‖ ≤ _
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one,← Real.norm_eq_abs];exact t.trans h),← Real.norm_eq_abs]
  exact t

omit [Fintype d] in
theorem wrap_add (x y : d → ℝ) : wrap (x+y) = wrap x+wrap y := rfl

omit [Fintype d] in
theorem wrap_sub (x y : d → ℝ) : wrap (x-y) = wrap x-wrap y := rfl

theorem linear (hK : 0 ≤ K) (l : ∀ x r, |lift g (x+r) - lift g x| ≤ K*‖r‖)
    (x h : UnitAddTorus d) : |g x - g (x-h)| ≤ K*‖h‖ := by
  have t := l (short (x-h)) (short h)
  simp only [lift,Function.comp_apply,wrap_add,project,sub_add_cancel] at t
  exact t.trans (mul_le_mul_of_nonneg_left (size h) hK)

theorem mixed (hg : ContDiff ℝ ∞ (lift g)) (hK : 0 ≤ K)
    (l : ∀ x y, ‖fderiv ℝ (lift g) y - fderiv ℝ (lift g) x‖ ≤ K*‖y-x‖) :
    Mixed g K := by
  intro x y r
  let b := short y
  let z := short (x-y-r)
  let a := short r
  let f := lift g
  let u := fun t => f (t+a) - f t
  have hf : Differentiable ℝ f := hg.differentiable (by simp)
  have e (t : d → ℝ) : HasFDerivAt u (fderiv ℝ f (t+a) - fderiv ℝ f t) t :=
    ((hf (t+a)).hasFDerivAt.comp t ((hasFDerivAt_id t).add_const a)).sub (hf t).hasFDerivAt
  have bound (t : d → ℝ) : ‖fderiv ℝ u t‖ ≤ K*‖a‖ := by
    rw [(e t).fderiv]
    simpa only [add_sub_cancel_left] using l t (t+a)
  have d' := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun t _ => (e t).differentiableAt) (fun t _ => bound t)
    convex_univ (mem_univ b) (mem_univ (b+z))
  rw [Real.norm_eq_abs,add_sub_cancel_left] at d'
  have v : u (b+z)-u b = (g x-g (y+r))-(g (x-r)-g y) := by
    simp only [u,f,lift,Function.comp_apply,b,z,a,wrap_add,project,
      show y+(x-y-r)=x-r by abel,sub_add_cancel]
    ring
  rw [v] at d'
  exact d'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (size r) hK) (size _)
    (norm_nonneg _) (by positivity))

theorem profile (a : LevelChart.Coordinates g) (hg : ContDiff ℝ ∞ (lift g)) :
    ∃ K, Profile g K := by
  let _ := a.finite
  obtain ⟨A,ha,l,_⟩ := LevelTaylor.estimates hg (LevelChart.periodic g)
  obtain ⟨B,hb,_,d'⟩ := LevelTaylor.derivative_bounds hg (LevelChart.periodic g)
  let K := max (LevelCooling.constant a.haarChart) (max A B)
  have u : A ≤ K := le_max_of_le_right (le_max_left _ _)
  have v : B ≤ K := le_max_of_le_right (le_max_right _ _)
  have k : 1 ≤ K := by linarith
  have s := linear (g:=g) (by linarith : 0 ≤ A) l
  have c : LipschitzWith ⟨A,by linarith⟩ g := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
    change |g x - g y| ≤ A * ‖x-y‖
    simpa only [sub_sub_cancel] using s x (x-y)
  refine ⟨K,k,c.continuous,fun T hT => ?_,fun x h => ?_,mixed hg (by linarith) ?_⟩
  · exact (LevelCooling.tail_volume a.haarChart a.lower hT).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le)
  · exact (s x h).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  · exact fun x y => (d' x y).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

#print axioms mixed
#print axioms profile

end Lattice.WaveLift
