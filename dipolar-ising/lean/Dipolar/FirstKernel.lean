module

public import Dipolar.StaggerBound

/-!
# Ten transverse terms at separation one

The ordinary tail is positive. The staggered tail starting at eleven
is negative when paired. These estimates give opposite sides of the
two bounds needed for the first stripe crossing.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.Wave Dipolar.KernelBounds
open Dipolar.Moments Dipolar.WidthKernel
namespace Dipolar.FirstKernel

def sign (alt : Bool) : ℝ := if alt then -1 else 1
def term (alt : Bool) (n : ℕ) := sign alt ^ n * coefficient 1 n

theorem transverse (alt : Bool) :
    Summable (term alt) ∧ kernel alt 1 = 2 * ∑' n, term alt n - term alt 0 := by
  let f := fun j : ℤ => mode alt j * coefficient 1 j
  have a (n : ℕ) : f n = term alt n := by cases alt <;> simp [f,mode,term,sign]
  have b (n : ℕ) : f (-(n:ℤ)) = term alt n := by
    rw [← a]
    cases alt <;> simp [f,mode,← Real.cos_int_mul_pi,neg_mul,coefficient]
  have s : Summable f := mode_sum _ (by norm_num)
  have s₁ : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have s₂ : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have e := Summable.tsum_of_nat_of_neg (f := f) s₁ s₂
  simp_rw [a,b] at e
  refine ⟨s₁.congr a,?_⟩
  change ∑' j, f j = _
  rw [e,two_mul,show f 0 = term alt 0 by simpa using a 0]

theorem paired : (∑' n : ℕ, term true (n+11)) ≤ 0 := by
  let f := fun n => term true (n+11)
  have s : Summable f := (summable_nat_add_iff 11).mpr (transverse true).1
  have e : Summable (fun k : ℕ => f (2*k)) := s.comp_injective (by intro i j h; omega)
  have o : Summable (fun k : ℕ => f (2*k+1)) := s.comp_injective (by
    intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  rw [(HasSum.even_add_odd (f := f) e.hasSum o.hasSum).tsum_eq,← e.tsum_add o]
  refine tsum_nonpos fun n => ?_
  have h : coefficient 1 (2*(n:ℝ)+1+11) ≤ coefficient 1 (2*(n:ℝ)+11) := by
    unfold coefficient
    apply rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  norm_num [f,term,sign,pow_add,pow_mul]
  linarith

def ordinary : List ExactPowers.Term :=
  [(1,1), (2,2), (5,2), (10,2), (17,2), (26,2), (37,2), (50,2), (65,2), (82,2), (101,2)]
def staggered : List ExactPowers.Term :=
  [(1,-1), (2,2), (5,-2), (10,2), (17,-2), (26,2), (37,-2), (50,2), (65,-2), (82,2), (101,-2)]

theorem term_eq (alt : Bool) (n : ℕ) :
    term alt n = sign alt ^ n * ExactPowers.power (1+n^2) := by
  rw [term,coefficient,ExactPowers.power]
  push_cast
  norm_num

set_option maxHeartbeats 1000000 in
theorem min_ordinary : 2015/1000 < kernel false 1 := by
  have a : 2015000000 < ExactPowers.certificate ordinary := by decide +kernel
  have b := ExactPowers.bound ordinary
  have c : (2015000000:ℝ) < ExactPowers.certificate ordinary := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have t : ExactPowers.value ordinary = 2 * ∑ n ∈ Finset.range 11, term false n - term false 0 := by
    norm_num [ExactPowers.value,ordinary,term_eq,sign,Finset.sum_range_succ]
    ring
  have pos : 0 ≤ ∑' n : ℕ, term false (n+11) := by
    refine tsum_nonneg fun n => ?_
    simp [term,sign,coefficient]
    positivity
  rw [(transverse false).2,← (transverse false).1.sum_add_tsum_nat_add 11]
  linarith only [b,c,t,pos]

set_option maxHeartbeats 1000000 in
theorem max_staggered : kernel true 1 < 4285/10000 := by
  have a : -428500000 < ExactPowers.certificate staggered := by decide +kernel
  have b := ExactPowers.bound staggered
  have c : (-428500000:ℝ) < ExactPowers.certificate staggered := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have t : ExactPowers.value staggered = term true 0 - 2 * ∑ n ∈ Finset.range 11, term true n := by
    norm_num [ExactPowers.value,staggered,term_eq,sign,Finset.sum_range_succ]
    ring
  rw [(transverse true).2,← (transverse true).1.sum_add_tsum_nat_add 11]
  linarith only [b,c,t,paired]

theorem first : D true 1 < 43/100 := by
  have b : D true 1 ≤ 400/399 * kernel true 1 := by
    have h : kernel true 1 = ∫ p, amplitude true p ∂law true := by
      simpa using representation true 0
    have i : Integrable (amplitude true) (law true) := by
      simpa using PhysicalMix.term_integrable true 0
    rw [D,widths,h,← integral_const_mul]
    apply integral_mono_ae ((data true).integrable 1) (i.const_mul _)
    filter_upwards [valid true,half_gap] with p v k
    obtain ⟨a,r,u⟩ := v
    have c := k.trans StaggerBound.exp_bound
    have q : 399/400 ≤ (1-ratio true p)*(1+ratio true p) := by nlinarith
    have t := sub_pos.mpr u
    rw [weight,profile,pow_one,show amplitude true p / (1-ratio true p)^2 *
      ((1-ratio true p)/(1+ratio true p)) =
      amplitude true p / ((1-ratio true p)*(1+ratio true p)) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left q a.le]
  linarith only [b,max_staggered]

end Dipolar.FirstKernel
