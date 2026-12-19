module

public import Dipolar.CheckerBound
public import Dipolar.StaircaseChecks

/-!
# Geometry of a law with zero square penalty

Multiply each site by the Néel sign. A vanishing square sum becomes
a zero mixed difference. A two-valued array with that property depends
on one coordinate. The choice of coordinate may vary with the sample.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.PlaneEnergy Dipolar.SpectralGap
open Dipolar.Corners Dipolar.AxialSum

namespace Dipolar.CheckerGeometry

def profile (v : Bool) (x : Config) :=
  ∀ i j : ℤ, spin (along v i + along (!v) j) x = sign j * spin (along v i) x
def flat (x : Config) := ∀ a, total (shift a x) = 0

def stagger (x : Config) (i j : ℤ) : Bool :=
  decide (sign i * sign j * spin (i,j) x = 1)

theorem stagger_eq (x : Config) (i j : ℤ) :
    (StaircaseChecks.spin (stagger x i j) : ℝ) = sign i * sign j * spin (i,j) x := by
  have h : |sign i * sign j * spin (i,j) x| = 1 := by
    rw [← Real.norm_eq_abs,norm_mul,norm_mul,sign_norm,sign_norm,spin_norm,one_mul,one_mul]
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp h with a|a <;>
    norm_num [StaircaseChecks.spin,stagger,a]

theorem mixed {x : Config} (z : flat x) (i j : ℤ) :
    StaircaseChecks.spin (stagger x (i+1) (j+1)) - StaircaseChecks.spin (stagger x i (j+1)) =
      StaircaseChecks.spin (stagger x (i+1) j) - StaircaseChecks.spin (stagger x i j) := by
  have h := z (i,j)
  simp only [total,spin_shift,zero_add,east,north,Prod.mk_add_mk,add_comm (1:ℤ)] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,Int.cast_sub,stagger_eq,stagger_eq,stagger_eq,stagger_eq,sign_add,sign_add,sign_one]
  linear_combination sign i * sign j * h

theorem horizontal (x : Config) : profile false x ↔
    ∀ i j : ℤ, spin (i,j) x = sign j * spin (i,0) x := by
  simp [profile,along,Prod.mk_add_mk]

theorem vertical (x : Config) : profile true x ↔
    ∀ i j : ℤ, spin (i,j) x = sign i * spin (0,j) x := by
  simp only [profile,along,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,
    Prod.mk_add_mk,zero_add,add_zero]
  exact forall_comm

theorem split {x : Config} (z : flat x) : profile false x ∨ profile true x := by
  rcases StaircaseChecks.zero_mixed_difference_rigidity (stagger x) (mixed z) with u|u
  · right
    apply (vertical x).mpr
    intro i j
    have e := congrArg (fun b => (StaircaseChecks.spin b : ℝ)) (u i j)
    simp only [stagger_eq,sign_zero,one_mul] at e
    apply mul_left_cancel₀ (show sign i * sign j ≠ 0 by
      intro h; have q := congrArg (fun r : ℝ => ‖r‖) h; simp only [norm_mul,sign_norm,norm_zero] at q; norm_num at q)
    rw [e,mul_mul_mul_comm,sign_square,one_mul]
  · left
    apply (horizontal x).mpr
    intro i j
    have e := congrArg (fun b => (StaircaseChecks.spin b : ℝ)) (u i j)
    simp only [stagger_eq,sign_zero,mul_one] at e
    apply mul_left_cancel₀ (show sign i * sign j ≠ 0 by
      intro h; have q := congrArg (fun r : ℝ => ‖r‖) h; simp only [norm_mul,sign_norm,norm_zero] at q; norm_num at q)
    rw [e,mul_comm (sign i) (sign j),mul_mul_mul_comm,sign_square,one_mul]

theorem flat_of_profile {x : Config} {v : Bool} (u : profile v x) : flat x := by
  rintro ⟨i,j⟩
  simp only [total,spin_shift,zero_add,east,north,Prod.mk_add_mk,add_comm (1:ℤ)]
  cases v
  · have f := (horizontal x).mp u
    rw [f i j,f (i+1) j,f i (j+1),f (i+1) (j+1),sign_add,sign_one]
    ring
  · have f := (vertical x).mp u
    rw [f i j,f (i+1) j,f i (j+1),f (i+1) (j+1),sign_add,sign_one]
    ring

theorem cancellation {x : Config} (z : flat x) (a : Site) :
    spin 0 x * spin a x - sign a.2 * (spin 0 x * spin (a.1,0) x) -
      sign a.1 * (spin 0 x * spin (0,a.2) x) + sign a.1 * sign a.2 = 0 := by
  rcases a with ⟨i,j⟩
  rcases split z with f|f
  · have u := (horizontal x).mp f
    simp only [u i j,u 0 j]
    change spin 0 x * _ - _ - sign i * (spin 0 x * (sign j * spin 0 x)) + _ = _
    linear_combination -sign i * sign j * spin_sq 0 x
  · have u := (vertical x).mp f
    simp only [u i j,u i 0]
    change spin 0 x * _ - sign j * (spin 0 x * (sign i * spin 0 x)) - _ + _ = _
    linear_combination -sign i * sign j * spin_sq 0 x

theorem transverse {x : Config} {v : Bool} (u : profile v x) (j : ℤ) :
    spin (along (!v) j) x = sign j * spin 0 x := by
  simpa only [show along v 0 = 0 by cases v <;> rfl,zero_add] using u 0 j

theorem cross_length {x : Config} {v : Bool} (u : profile v x) :
    LineGain.length (!v) x = 1 := by
  have p (a : Site) (h : spin a x = -spin 0 x) : x 0 ≠ x a := by
    intro e
    unfold spin at h
    rw [← e] at h
    split at h <;> linarith
  apply LineGain.inactive
  · exact p _ (by rw [transverse u,sign_one,neg_one_mul])
  · exact p _ (by rw [← along_neg,transverse u,sign_neg,sign_one,neg_one_mul])

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem neutral (inv : Invariant μ) (z : ∀ᵐ x ∂μ, flat x) :
    cost (pair μ) = 0 ∧ magnetization μ = 0 := by
  have h : cost (pair μ) = 0 := by
    rw [← Corners.mean inv]
    apply integral_eq_zero_of_ae
    filter_upwards [z] with x hx
    have q := hx 0
    rw [shift_zero] at q
    simp [penalty,q]
  exact ⟨h,abs_nonpos_iff.mp (by linarith only [Corners.field inv,h])⟩

theorem zero_excess (z : ∀ᵐ x ∂μ, flat x) (a : Site) : excess (pair μ) a = 0 := by
  have h : (∫ x, spin 0 x * spin a x - sign a.2 * (spin 0 x * spin (a.1,0) x) -
      sign a.1 * (spin 0 x * spin (0,a.2) x) + sign a.1 * sign a.2 ∂μ) = 0 :=
    integral_eq_zero_of_ae (z.mono fun x hx => cancellation hx a)
  have sub {f g : Config → ℝ} (hf : Continuous f) (hg : Continuous g) :
      (∫ x, f x - g x ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
    integral_sub (Corners.integrable hf) (Corners.integrable hg)
  rw [Corners.add,sub,sub,integral_const_mul,integral_const_mul] at h <;> try fun_prop
  simpa only [excess,pair,integral_const,probReal_univ,one_smul] using h

theorem no_residual (z : ∀ᵐ x ∂μ, flat x) : residual (pair μ) = 0 := by
  simp [PlaneEnergy.residual,zero_excess z]

end Dipolar.CheckerGeometry
