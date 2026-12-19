module

public import Dipolar.HeatCoefficients

/-!
# A lower bound on the retained Gaussian mass by translating the time variable
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Set (Ioi)
open Dipolar.PlaneKernel (interaction radiusSq density)
open Dipolar.HeatCoefficients (radial exactWeight)
namespace Dipolar.MiddleShift

variable {i j : ℕ} {T t : ℝ}

def norm (a b : ℝ) := √(a^2+b^2)

theorem norm_sq (a b : ℝ) : norm a b ^ 2 = a^2 + b^2 :=
  Real.sq_sqrt (by positivity)

theorem dual (a b : ℝ) (e : 0 ≤ t) (p : 0 ≤ T) :
    a*√t + b*√T ≤ norm a b * √(t+T) := by
  have v : (a*√t + b*√T)^2 ≤ (norm a b * √(t+T))^2 := by
    rw [mul_pow,norm_sq,Real.sq_sqrt (add_nonneg e p)]
    have k := sq_nonneg (b*√t-a*√T)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt e,Real.sq_sqrt p] at k
    rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt e,Real.sq_sqrt p]
    linarith only [k]
  exact le_of_sq_le_sq v (by unfold norm;positivity)

theorem shift (p : 0 ≤ T) (u : 0 < i) (j : ℕ) :
    IntegrableOn (fun x => radial i j (x+T)) (Ioi 0) ∧
      (∫ x in Ioi 0, radial i j (x+T)) = ∫ x in Ioi T, radial i j x := by
  have a := measurePreserving_add_right volume T
  have b := measurableEmbedding_addRight T
  have e : (fun x => x+T) ⁻¹' Ioi T = Ioi 0 := by ext x;simp
  have c := (a.integrableOn_comp_preimage b).mpr
    ((HeatCoefficients.finite u j).mono_set (Set.Ioi_subset_Ioi p))
  have d := a.setIntegral_preimage_emb b (radial i j) (Ioi T)
  rw [e] at c d
  exact ⟨c,d⟩

def tail (T r : ℝ) := (2*√T/√π)/r

theorem point (a b : ℝ) (p : 0 ≤ T) (e : 0 ≤ t) (i j : ℕ) :
    let r := radiusSq (i,j)
    exp (-(r*T)) * (a*radial i j t + b*((2*√T/√π)*exp (-r*t))) ≤
      norm a b * radial i j (t+T) := by
  dsimp only
  have u := mul_le_mul_of_nonneg_right (dual a b e p)
    (show 0 ≤ 2/√π*exp (-(radiusSq (i,j)*t))*exp (-(radiusSq (i,j)*T)) by positivity)
  simp only [radial,HeatRetained.measure,mul_add,neg_add,Real.exp_add,neg_mul]
  convert u using 1 <;> ring

theorem radius (u : 0 < i) (j : ℕ) : 0 < radiusSq (i,j) := by
  simp only [radiusSq,Int.cast_natCast]
  positivity

theorem weighted (a b : ℝ) (p : 0 ≤ T) (u : 0 < i) (j : ℕ) :
    let r := radiusSq (i,j)
    exp (-(r*T)) * (a*interaction (i,j) + b*tail T r) ≤
      norm a b * (∫ t in Ioi T, radial i j t) := by
  dsimp only
  obtain ⟨q,s⟩ := shift p u j
  have r := neg_neg_of_pos (radius u j)
  have g := (HeatCoefficients.finite u j).const_mul a
  have h := ((integrableOn_exp_mul_Ioi r 0).const_mul (2*√T/√π)).const_mul b
  have z := setIntegral_mono_on ((g.add h).const_mul (exp (-(radiusSq (i,j)*T))))
    (q.const_mul (norm a b)) measurableSet_Ioi (fun t e => point a b p (le_of_lt e) i j)
  simp only [Pi.add_apply,integral_const_mul] at z
  rw [integral_add g h,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_exp_mul_Ioi r,HeatCoefficients.total u,s] at z
  simpa only [mul_zero,Real.exp_zero,neg_div_neg_eq,← mul_div_assoc,mul_one,tail] using z

theorem bound (p : 0 ≤ T) (u : 0 < i) (j : ℕ) :
    let r := radiusSq (i,j)
    2*exp (-(r*T))*norm (interaction (i,j)) (tail T r) ≤ exactWeight T i j := by
  dsimp only
  let a := interaction (i,j)
  let b := tail T (radiusSq (i,j))
  have g := weighted a b p u j
  change exp _ * (a*a + b*b) ≤ _ at g
  rw [← sq,← sq,← norm_sq] at g
  have x : 0 < a := Real.rpow_pos_of_pos (radius u j) _
  have l : 0 < norm a b := by unfold norm;positivity
  apply le_of_mul_le_mul_left _ l
  unfold exactWeight
  change norm a b * (2 * exp _ * norm a b) ≤ _
  linarith only [g]

end Dipolar.MiddleShift
