module

public import Dipolar.PhysicalMix

/-!
# Size and positivity of the physical line interactions

Both kernels are strictly positive and summable. The ordinary kernel
retains the zero shift, of size 2/n². A half-period offset excludes that
shift and gives exponential decay at rate π.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open Dipolar.Wave Dipolar.Periodization Dipolar.PhysicalMix
namespace Dipolar.KernelBounds

instance law_nonzero (alt : Bool) : NeZero (law alt) := by
  have h : Ioo (0:ℝ) 1 ×ˢ ({0} : Set ℤ) ⊆ region alt := by
    rintro ⟨x,j⟩ ⟨hx,hj⟩
    change j = 0 at hj
    subst j
    refine ⟨hx.1,?_⟩
    cases alt <;> simp [other,shift] <;> linarith [hx.1]
  have p : 0 < base (region alt) := by
    refine lt_of_lt_of_le ?_ (measure_mono h)
    rw [base,Measure.prod_prod,volume_Ioo,Measure.count_singleton]
    simp
  refine ⟨fun e => ?_⟩
  have q := congrArg (fun μ : Measure Space => μ univ) e
  exact p.ne' (by simpa [law] using q)

theorem kernel_pos (alt : Bool) (n : ℕ) : 0 < kernel alt (n+1) := by
  rw [representation]
  have h : ∀ᵐ p ∂law alt, 0 < amplitude alt p * ratio alt p ^ n :=
    (valid alt).mono fun _ hp => mul_pos hp.1 (pow_pos hp.2.1 _)
  apply lt_of_le_of_ne (integral_nonneg_of_ae (h.mono fun _ hp => hp.le))
  intro eq
  have z := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ hp => hp.le)
    (PhysicalMix.term_integrable alt n)).mp eq.symm
  obtain ⟨p,hp,ep⟩ := (h.and z).exists
  exact hp.ne' ep

def transverse (j : ℤ) := |(j:ℝ)| ^ (-(3/2:ℝ)) + if j=0 then 1 else 0

theorem transverse_sum : Summable transverse := by
  refine (summable_abs_int_rpow (by norm_num : (1:ℝ)<3/2)).add ?_
  exact summable_of_ne_finset_zero (s := {0}) fun j hj => ite_eq_right (by simpa using hj)

theorem term_bound (alt : Bool) {n : ℝ} (hn : 1 ≤ n) (j : ℤ) :
    ‖mode alt j * coefficient n j‖ ≤ transverse j * n ^ (-(3/2:ℝ)) := by
  have mode_abs : |mode alt j| = 1 := by cases alt <;> simp [mode,abs_zpow]
  have pn : 0 < n := zero_lt_one.trans_le hn
  rw [Real.norm_eq_abs,abs_mul,mode_abs,one_mul,coefficient,abs_of_nonneg (by positivity)]
  by_cases hj : j = 0
  · subst j
    have h : 1 ≤ transverse 0 := by unfold transverse; simp
    exact (rpow_le_rpow_of_nonpos pn (by push_cast; nlinarith : n ≤ n^2 + ((0:ℤ):ℝ)^2)
      (by norm_num : -(3/2:ℝ) ≤ 0)).trans (le_mul_of_one_le_left (by positivity) h)
  · have jpos : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    rw [transverse,ite_eq_right hj,add_zero,← mul_rpow jpos.le pn.le]
    exact rpow_le_rpow_of_nonpos (mul_pos jpos pn)
      (by nlinarith [sq_nonneg (n-|(j:ℝ)|),sq_abs (j:ℝ)]) (by norm_num)

theorem mode_sum (alt : Bool) {n : ℝ} (hn : 1 ≤ n) :
    Summable (fun j : ℤ => mode alt j * coefficient n j) :=
  (transverse_sum.mul_right _).of_norm_bounded (term_bound alt hn)

theorem kernel_sum (alt : Bool) : Summable (fun n : ℕ => kernel alt (n+1)) := by
  have u := (summable_nat_add_iff 1).mpr (summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1))
  apply (u.mul_left (∑' j, transverse j)).of_norm_bounded
  intro n
  have hn : 1 ≤ (n:ℝ)+1 := by simp
  refine (norm_tsum_le_tsum_norm (mode_sum alt hn).norm).trans ?_
  rw [Nat.cast_add,Nat.cast_one,← tsum_mul_right]
  exact (mode_sum alt hn).norm.tsum_le_tsum (term_bound alt hn) (transverse_sum.mul_right _)

theorem half_gap : ∀ᵐ p ∂law true, ratio true p ≤ exp (-π) := by
  filter_upwards [ae_restrict_mem (μ := base) (region_measurable true)] with p hp
  rcases p with ⟨x,j⟩
  obtain ⟨a,b⟩ := hp
  have h : 1/2 ≤ other true (x,j) + x := by
    simp only [other,shift,ite_true] at a b ⊢
    rcases le_or_gt 0 j with hj|hj
    · linarith [show (0:ℝ) ≤ j by exact_mod_cast hj]
    · linarith [show (j:ℝ) ≤ -1 by exact_mod_cast (show j ≤ -1 by omega)]
  rw [ratio,exp_le_exp]
  change -(2*π) * (other true (x,j) + x) ≤ _
  nlinarith [Real.pi_pos]

theorem staggered_decay (n : ℕ) :
    kernel true (n+1) ≤ kernel true 1 * exp (-π)^n := by
  have e : kernel true 1 = ∫ p, amplitude true p ∂law true := by
    simpa using representation true 0
  have ia : Integrable (amplitude true) (law true) := by
    simpa using PhysicalMix.term_integrable true 0
  rw [representation,e,← integral_mul_const]
  apply integral_mono_ae (PhysicalMix.term_integrable true n) (ia.mul_const _)
  filter_upwards [half_gap,valid true] with p h v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.2.1.le h n) v.1.le

theorem ordinary_lower {n : ℝ} (hn : 0 < n) : 2 / n^2 ≤ kernel false n := by
  let g := fun x : ℝ => x * exp (-(4*π*n*x))
  have h : IntegrableOn g (Ioi 0) := by
    simpa only [g,rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (show (-1:ℝ)<1 by norm_num)
        (show (0:ℝ)<1 by norm_num) (by positivity : 0 < 4*π*n))
  have lower : (Ioi 0).indicator g ≤ overlap false n := by
    intro x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx,overlap]
      have b := (pulse_sum hn (x+shift false)).le_tsum 0 (fun j _ => pulse_nonneg n _)
      simp [shift] at b
      simp only [shift,ite_false,add_zero,Bool.false_eq_true]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b (pulse_nonneg n x))
      unfold pulse g
      rw [mul_mul_mul_comm,Real.mul_self_sqrt hx.le,← exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem hx,overlap,pulse_zero n (le_of_not_gt hx),mul_zero]
  have b := integral_mono ((integrable_indicator_iff measurableSet_Ioi).mpr h)
    (overlap_integrable false hn) lower
  rw [integral_indicator measurableSet_Ioi,kernel_eq false hn] at b
  have e : (∫ x in Ioi 0, g x) = (1 / (4*π*n))^2 := by
    have gamma : Real.Gamma 2 = 1 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,mul_one]
    simpa only [g,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,gamma,mul_one,Real.rpow_two] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 2 by norm_num)
        (by positivity : 0 < 4*π*n)
  apply le_of_mul_le_mul_left _ scale_pos
  refine le_trans (le_of_eq ?_) b
  rw [e,scale]
  field_simp
  ring

end Dipolar.KernelBounds
