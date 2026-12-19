module

public import Continuum.FermiSum

/-!
# The exact integrated entropy of a logistic profile
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Real (exp log)
open Continuum.BoseSum (heat potential energy mass)
open Real (sigmoid)
open Continuum.FermiSum (soft filled mean)
open Continuum.Renyi (entropy)
namespace Continuum.RenyiMean

def profile (α x : ℝ) := entropy α (sigmoid x)

def value (α : ℝ) := Real.pi^2/6*(1+α⁻¹)

theorem reflect (α x : ℝ) : profile α (-x) = profile α x := by
  rw [profile,profile,Real.sigmoid_neg,Renyi.reflect]

theorem interior (x : ℝ) : sigmoid x ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.sigmoid_pos x,Real.sigmoid_lt_one x⟩

theorem inverse (x : ℝ) : LogisticTransform.logit (sigmoid x) = x := by
  have v := Real.sigmoid_injective (LogisticLaw.inverse (interior x))
  rw [LogisticTransform.logit,Real.log_div (Real.sigmoid_pos _).ne'
    (sub_pos.mpr (Real.sigmoid_lt_one _)).ne']
  exact v

theorem strip (α x : ℝ) :
    RenyiStrip.H α (x:ℂ) = Complex.ofReal (profile α x) := by
  have a := RenyiTransform.value (interior x) α
  rwa [inverse] at a

theorem real_soft (a x : ℝ) :
    FermiLog.soft ((a:ℂ) * ((-x:ℝ):ℂ)) = Complex.ofReal (soft a x) := by
  rw [← Complex.ofReal_mul,RenyiTransform.soft_real,mul_neg,soft,heat]

theorem one (x : ℝ) : profile 1 x = soft 1 x + filled 1 x := by
  apply Complex.ofReal_injective
  rw [← reflect,← strip,RenyiStrip.H,ite_eq_left rfl,RenyiTransform.soft_real]
  rw [soft,filled,heat,FermiLog.fill,← Complex.ofReal_exp,one_mul]
  push_cast
  ring

theorem other {α : ℝ} (n : α ≠ 1) (x : ℝ) :
    profile α x = (soft α x - α*soft 1 x)/(1-α) := by
  apply Complex.ofReal_injective
  rw [← reflect,← strip,RenyiStrip.H,ite_eq_right n,real_soft,
    RenyiTransform.soft_real,show soft 1 x = log (1 + exp (-x)) by simp [soft,heat]]
  push_cast
  rfl

variable {α : ℝ}

theorem half (p : 0 < α) :
    IntegrableOn (profile α) (Ioi 0) ∧ (∫ x in Ioi 0, profile α x) = value α/2 := by
  obtain ⟨i,a⟩ := FermiSum.first zero_lt_one
  by_cases n : α = 1
  · subst α
    obtain ⟨h,b⟩ := FermiSum.second zero_lt_one
    rw [show profile 1 = fun x => soft 1 x + filled 1 x from funext one]
    refine ⟨i.add h,?_⟩
    rw [integral_add i h,a,b,mean,value,inv_one]
    ring
  obtain ⟨k,h⟩ := FermiSum.first p
  rw [show profile α = fun x => (soft α x - α*soft 1 x)/(1-α) from funext (other n)]
  refine ⟨(k.sub' (i.const_mul α)).div_const _,?_⟩
  rw [integral_div,integral_sub k (i.const_mul _),integral_const_mul,a,h,mean,mean,value]
  have j : 1-α ≠ 0 := sub_ne_zero.mpr (Ne.symm n)
  field_simp
  ring

theorem total (p : 0 < α) :
    Integrable (profile α) ∧ (∫ x, profile α x) = value α := by
  obtain ⟨k,h⟩ := half p
  have s := k.comp_neg
  rw [neg_Ioi,neg_zero,show (fun x => profile α (-x)) = profile α from funext (reflect α)] at s
  have a := (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp s
  have u := a.union k
  rw [Iic_union_Ioi,integrableOn_univ] at u
  refine ⟨u,?_⟩
  have w := integral_comp_neg_Ioi 0 (profile α)
  simp_rw [neg_zero,reflect,h] at w
  rw [← integral_add_compl measurableSet_Ioi u,compl_Ioi,h,← w]
  ring

end Continuum.RenyiMean
