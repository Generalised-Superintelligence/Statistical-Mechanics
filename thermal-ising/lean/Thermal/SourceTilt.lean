module

public import Thermal.Gibbs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Response to a finite source

The score and perturbation are in log-weight units. No hypothesis on
the support of the underlying configuration space is needed beyond
finiteness and nonemptiness.
-/

@[expose] public section
noncomputable section
open Finset Real Set
namespace Thermal.SourceTilt

variable {Ω : Type*} [Fintype Ω]
variable (H F : Ω → ℝ)

def tilt (t : ℝ) (x : Ω) := H x + t * F x

def mean (f : Ω → ℝ) := Gibbs.avg 1 H f

def cov (f g : Ω → ℝ) := mean H (fun x => f x * g x) - mean H f * mean H g

def logSum := log (Gibbs.Z 1 H)

def num (f : Ω → ℝ) := ∑ x, exp (H x) * f x

theorem fraction (f : Ω → ℝ) : mean H f = num H f / Gibbs.Z 1 H := by
  simp only [mean,Gibbs.avg,Gibbs.weight,one_mul,num,div_mul_eq_mul_div,sum_div]

theorem partition (t : ℝ) :
    HasDerivAt (fun u => Gibbs.Z 1 (tilt H F u)) (num (tilt H F t) F) t := by
  simp only [Gibbs.Z,one_mul,num,tilt]
  refine HasDerivAt.fun_sum ?_
  intro i _
  simpa using (((hasDerivAt_id' t).mul_const (F i)).const_add (H i)).exp

theorem numerator (t : ℝ) (f : Ω → ℝ) :
    HasDerivAt (fun u => num (tilt H F u) f)
      (num (tilt H F t) (fun x => F x * f x)) t := by
  simp only [num,tilt]
  refine HasDerivAt.fun_sum ?_
  intro i _
  simpa [mul_assoc] using
    ((((hasDerivAt_id' t).mul_const (F i)).const_add (H i)).exp.mul_const (f i))

variable [Nonempty Ω]

theorem derivative (t : ℝ) :
    HasDerivAt (fun u => logSum (tilt H F u)) (mean (tilt H F t) F) t := by
  rw [fraction]
  exact (partition H F t).log (Gibbs.Zpos ..).ne'

theorem response (t : ℝ) (f : Ω → ℝ) :
    HasDerivAt (fun u => mean (tilt H F u) f) (cov (tilt H F t) F f) t := by
  have z := (Gibbs.Zpos 1 (tilt H F t)).ne'
  have d := (numerator H F t f).div (partition H F t) z
  simp only [cov,fraction]
  convert d using 1
  · field_simp

theorem taylor : ∃ t ∈ Ioo (0:ℝ) 1,
    logSum (tilt H F 1) - logSum H = mean H F + cov (tilt H F t) F F / 2 := by
  let b := mean H F
  let c := logSum (tilt H F 1) - logSum H - b
  let g := fun u => logSum (tilt H F u) - b*u - c*(u*u)
  let d := fun u => mean (tilt H F u) F - b - c*(u+u)
  have hg (u) : HasDerivAt g (d u) u := by
    have h := hasDerivAt_id' u
    simpa only [one_mul,mul_one,g,d] using!
      (((derivative H F u).sub (h.const_mul b)).sub ((h.mul h).const_mul c))
  have z : tilt H F 0 = H := by ext; simp [tilt]
  obtain ⟨s,hs,r⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (continuous_iff_continuousAt.mpr (fun u => (hg u).continuousAt) |>.continuousOn)
    (fun u _ => hg u)
  have h : d s = 0 := by rw [r]; simp [g,c,z]
  let m := fun u => mean (tilt H F u) F
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope m (fun u => cov (tilt H F u) F F)
    hs.1 (continuous_iff_continuousAt.mpr (fun u => (response H F u F).continuousAt)
      |>.continuousOn) (fun u _ => response H F u F)
  refine ⟨t,⟨ht.1,ht.2.trans hs.2⟩,?_⟩
  simp only [m,z,sub_zero] at e
  have w := (eq_div_iff hs.1.ne').mp e
  have hc : cov (tilt H F t) F F = 2*c := by
    apply mul_right_cancel₀ hs.1.ne'
    unfold d b at h
    linarith only [w,h]
  rw [hc]
  unfold c b
  ring

theorem upper (A : ℝ) (bound : ∀ t ∈ Ioo (0:ℝ) 1, cov (tilt H F t) F F ≤ A) :
    logSum (tilt H F 1) - logSum H ≤ mean H F + A/2 := by
  obtain ⟨t,ht,e⟩ := taylor H F
  rw [e]
  exact add_le_add le_rfl (by linarith only [bound t ht])

theorem lower : mean H F ≤ logSum (tilt H F 1) - logSum H := by
  have r := Gibbs.support 1 H (tilt H F 1) zero_lt_one
  have h : (fun x => tilt H F 1 x - H x) = F := by ext; simp [tilt]
  simp only [h,Gibbs.free,div_one] at r
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact r)

end Thermal.SourceTilt
