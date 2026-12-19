module

public import Dipolar.TrialEnergy
public import Mathlib.NumberTheory.ZetaValues

/-!
# Exponential accuracy of the field upper bound

The central mode sums to the odd part of the Basel series. The other
modes decay at least as fast as exp(-2πn) for separation n. We keep
an explicit remainder, valid even at the first positive width.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real Dipolar.PhysicalMix Dipolar.ZeroMode
open Dipolar.Periodization (kernel)
open Dipolar.TrialEnergy (index)
open scoped Asymptotics

namespace Dipolar.FieldTail

def q := exp (-(2*π))
def lead (h : ℕ) := π^2/(2*(h:ℝ)^2)
def main (h j : ℕ) := 2/((↑((2*j+1)*h : ℕ) : ℝ)^2)

theorem rate : 0 < q ∧ q < 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith [pi_pos])⟩

theorem off : ∀ᵐ p ∂law false, p ∉ central → ratio false p ≤ q := by
  filter_upwards [ae_restrict_mem (μ := base) (region_measurable false)] with p hp
  rcases p with ⟨x,j⟩
  obtain ⟨a,b⟩ := hp
  intro hj
  change j ≠ 0 at hj
  have h : 1 ≤ other false (x,j) + x := by
    simp [other,Periodization.shift] at a b ⊢
    rcases le_or_gt 0 j with k|k
    · linarith [show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega)]
    · linarith [show (j:ℝ) ≤ -1 by exact_mod_cast (show j ≤ -1 by omega)]
  rw [ratio,q,exp_le_exp]
  change -(2*π) * (other false (x,j) + x) ≤ _
  nlinarith only [h,pi_pos]

theorem residual (n : ℕ) :
    0 ≤ kernel false (n+1) - 2/((n:ℝ)+1)^2 ∧
    kernel false (n+1) - 2/((n:ℝ)+1)^2 ≤ 7*q^n := by
  have i := term_integrable false n
  rw [representation,← (power n).2,← setIntegral_compl ZeroMode.measurable i]
  have p := pow_nonneg rate.1.le n
  have g : ∀ᵐ t ∂law false, 0 ≤ amplitude false t :=
    (valid false).mono (fun _ h => h.1.le)
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (valid false)] with t ht
    exact mul_nonneg ht.1.le (pow_nonneg ht.2.1.le n)
  calc
    _ ≤ ∫ t in centralᶜ, amplitude false t*q^n ∂law false := by
      apply setIntegral_mono_ae_restrict i.integrableOn
        (EdgeMean.mass.1.mul_const _).integrableOn
      filter_upwards [ae_restrict_of_ae off,ae_restrict_of_ae (valid false),
        ae_restrict_mem ZeroMode.measurable.compl] with t ht u v
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.2.1.le (ht v) _) u.1.le
    _ ≤ 7*q^n := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral EdgeMean.mass.1 g).trans
        (EdgeMean.mass.2.trans_le Quadrature.crude)) p

theorem odd : HasSum (fun j : ℕ => 1/((↑(2*j+1 : ℕ) : ℝ)^2)) (π^2/8) := by
  have a : HasSum (fun j : ℕ => 1/((↑(2*j : ℕ) : ℝ)^2)) (π^2/6 * (1/4)) := by
    convert hasSum_zeta_two.mul_right (1/4) using 1
    ext j
    push_cast
    rw [mul_pow]
    ring
  have b := hasSum_zeta_two.summable.comp_injective
    (show Function.Injective (fun j : ℕ => 2*j+1) by intro j k h;dsimp at h;omega)
  have e := tsum_even_add_odd (f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2) a.summable b
  rw [a.tsum_eq,hasSum_zeta_two.tsum_eq] at e
  have z : (∑' j : ℕ, 1/((↑(2*j+1 : ℕ) : ℝ)^2)) = π^2/8 := by linarith only [e]
  rw [← z]
  exact b.hasSum

theorem leading (h : ℕ) : HasSum (main h) (lead h/2) := by
  convert odd.mul_right (2/(h:ℝ)^2) using 1
  · ext j
    rw [main,Nat.cast_mul _ h,mul_pow]
    ring
  · unfold lead
    ring

def tail (h j : ℕ) := kernel false (↑((2*j+1)*h : ℕ)) - main h j
def constant := 14*q⁻¹*(1-q)⁻¹

theorem term {h : ℕ} (p : 0 < h) (j : ℕ) :
    0 ≤ tail h j ∧ tail h j ≤ 7*q^(h-1)*q^j := by
  have e := residual (index h j)
  have i : h-1+j ≤ index h j :=
    Nat.add_le_add_left (by nlinarith : j ≤ 2*h*j) _
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,TrialEnergy.step p] at e
  unfold tail main
  refine ⟨e.1,e.2.trans ?_⟩
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rate.1.le rate.2.le i) (by norm_num)

theorem bound {h : ℕ} (p : 0 < h) :
    0 ≤ TrialEnergy.ceiling h - lead h ∧
    TrialEnergy.ceiling h - lead h ≤ constant * exp (-(2*π)*h) := by
  have k := TrialEnergy.price_sum p
  have l := leading h
  have a : Summable (tail h) := k.sub l.summable
  have e : TrialEnergy.ceiling h - lead h = 2 * (∑' j, tail h j) := by
    rw [TrialEnergy.ceiling,show tail h = fun j => kernel false (↑((2*j+1)*h : ℕ)) -
      main h j from rfl,k.tsum_sub l.summable,l.tsum_eq]
    ring
  have g := summable_geometric_of_lt_one rate.1.le rate.2
  have u := a.tsum_le_tsum (fun i => (term p i).2) (g.mul_left (7*q^(h-1)))
  rw [tsum_mul_left,tsum_geometric_of_lt_one rate.1.le rate.2] at u
  rw [e]
  refine ⟨mul_nonneg (by norm_num) (tsum_nonneg fun i => (term p i).1),
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans ?_⟩
  rw [mul_comm (-(2*π)),exp_nat_mul,← show q=exp (-(2*π)) from rfl,
    show q^h=q^(h-1)*q by rw [← pow_succ,Nat.sub_add_cancel p],constant]
  have b := rate.1
  exact le_of_eq (by field_simp;ring)

theorem asymptotic :
    (fun h : ℕ => TrialEnergy.ceiling h - π^2/(2*(h:ℝ)^2)) =O[atTop]
    (fun h : ℕ => exp (-(2*π)*h)) := by
  apply Asymptotics.IsBigO.of_bound constant
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h p
  rw [← lead,Real.norm_of_nonneg (bound p).1,Real.norm_of_nonneg (exp_pos _).le]
  exact (bound p).2

end Dipolar.FieldTail
