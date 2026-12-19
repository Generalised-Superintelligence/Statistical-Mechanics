module

public import Lattice.FlowRelative
public import Lattice.WarmBoundaryApprox
public import Lattice.FlowLogistic
public import Lattice.InsertionTest

/-!
# The two-point boundary functional in logistic coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.WarmU (blend U integrand)
open Lattice.FlowLogistic (p)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.LogisticLaw (density)
open Continuum.RenyiMean (interior)
namespace Lattice.Pulse

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}

def spike (f : ℝ → ℝ) (a b z : ℝ) :=
  f (blend a b (sigmoid z)) - (1-sigmoid z)*f a - sigmoid z*f b

theorem representation (f : ℝ → ℝ) (a b : ℝ) :
    U f a b = ∫ z : ℝ, spike f a b z := by
  rw [U,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  change (∫ t, integrand f a b t ∂Continuum.SpectrumCount.domain) = _
  rw [Continuum.LogisticCoordinate.integral]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro z
  have h := interior z
  have j : 0 < sigmoid z*(1-sigmoid z) := mul_pos h.1 (sub_pos.mpr h.2)
  dsimp only [density,integrand,spike]
  rw [mul_div_cancel₀ _ j.ne']

theorem reflect (f : ℝ → ℝ) (a b : ℝ) : U f b a = U f a b := by
  rw [representation,representation,← integral_neg_eq_self (spike f a b)]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro z
  dsimp only [spike]
  rw [sigmoid_neg,sub_sub_cancel,show blend a b (1-sigmoid z)=blend b a (sigmoid z) by
    unfold blend;ring]
  ring

theorem equal (f : ℝ → ℝ) (a : ℝ) : U f a a = 0 := by
  rw [representation]
  have k : spike f a a = 0 := by
    funext z
    rw [spike,show blend a a (sigmoid z) = a by unfold blend;ring]
    simp
    ring
  simp [k]

theorem ends (hα : 0 < α) : U (entropy α) 0 1 = weight α := by
  rw [representation]
  have j : spike (entropy α) 0 1 = Continuum.RenyiMean.profile α := by
    funext z
    simp [spike,blend,InsertionTest.zero hα,InsertionTest.one hα,Continuum.RenyiMean.profile]
  rw [j]
  exact (Continuum.RenyiMean.total hα).2

def decay (q s : ℝ) := exp (-q*|s|)

theorem positive (q s : ℝ) : 0 < decay q s := exp_pos _

theorem integrable (hq : 0 < q) : Integrable (decay q) := by
  have w : decay q = Continuum.ChordEntropy.tailWeight q 0 := by
    funext z
    simp [decay,Continuum.ChordEntropy.tailWeight]
  rw [w]
  exact Continuum.ChordEntropy.weight_integrable hq 0

theorem le_one (hq : 0 ≤ q) (s : ℝ) : decay q s ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (abs_nonneg s))

theorem near_zero {x : ℝ} (hx : x ≤ 0) : sigmoid x ≤ decay 1 x := by
  rw [decay,abs_of_nonpos hx,neg_one_mul,neg_neg,sigmoid_def,inv_le_iff_one_le_mul₀ (by positivity)]
  rw [exp_neg]
  field_simp
  linarith [exp_pos x]

theorem near_one {x : ℝ} (hx : 0 ≤ x) : 1-sigmoid x ≤ decay 1 x := by
  simpa only [sigmoid_neg,decay,abs_neg] using near_zero (neg_nonpos.mpr hx)

theorem power (q x : ℝ) : decay 1 x ^ q = decay q x := by
  rw [decay,decay,← exp_mul]
  congr 1
  ring

#print axioms ends
#print axioms representation

end Lattice.Pulse
