module

public import Dipolar.TailBarrier

/-!
# The energy expansion with explicit finite-width bounds
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
open Dipolar.StaggeredSelection (cube)
open Finset
open Dipolar.RunRemainder
namespace Dipolar.RunExpansion

open Dipolar.PhysicalMix Dipolar.ZeroMode Dipolar.Periodization Dipolar.Wave
open Dipolar.HarmonicLine (K block)
open Dipolar.HarmonicBounds (mass)
open MeasureTheory

private lemma harmonic : ∀ᵐ p ∂law false,
    p ∉ central → ratio false p ≤ exp (-(2*π)) := by
  filter_upwards [ae_restrict_mem (μ := PhysicalMix.base) (region_measurable false)] with p hp
  rcases p with ⟨x,j⟩
  obtain ⟨u,v⟩ := hp
  intro h
  change j ≠ 0 at h
  have A : 1 ≤ other false (x,j) + x := by
    simp [other,shift] at u v ⊢
    rcases le_or_gt 0 j with k|k
    · linarith [show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega)]
    · linarith [show (j:ℝ) ≤ -1 by exact_mod_cast (show j ≤ -1 by omega)]
  rw [ratio,exp_le_exp]
  change -(2*π) * (other false (x,j) + x) ≤ _
  nlinarith only [pi_pos,A]

def remnant (w : ℕ) := exp (2*π) * exp (-(2*π)*w)

private lemma bound {w : ℕ} (hw : 0 < w) :
    K w - π^2/(3*w^2) ≤ remnant w / 20 := by
  have p : 0 < remnant w := by unfold remnant; positivity
  calc
    _ ≤ mass * (2*remnant w) := by
      rw [← HarmonicLine.residue hw,HarmonicBounds.mass,← integral_mul_const]
      apply setIntegral_mono_ae_restrict (HarmonicLine.integrable hw).integrableOn
        (EdgeMean.mass.1.mul_const _).integrableOn
      filter_upwards [ae_restrict_of_ae (valid false),ae_restrict_of_ae off_center,
        ae_restrict_of_ae harmonic,ae_restrict_mem ZeroMode.measurable.compl] with t ht l u v
      apply mul_le_mul_of_nonneg_left _ ht.1.le
      have e : ratio false t^w ≤ 1/400 := (pow_le_of_le_one ht.2.1.le ht.2.2.le hw.ne').trans (l v)
      have f : ratio false t^(w-1) ≤ remnant w := by
        refine (pow_le_pow_left₀ ht.2.1.le (u v) _).trans_eq ?_
        rw [remnant,← exp_add,← exp_nat_mul,Nat.cast_sub hw,Nat.cast_one]
        congr 1
        ring
      rw [block,div_le_iff₀ (by linarith)]
      nlinarith only [f,e,p]
    _ ≤ _ := by nlinarith only [HarmonicBounds.density.2,p]

theorem modes {w : ℕ} (hw : 0 < w) :
    |line w - 2/(center w)^2| ≤ remnant w := by
  have e : 4 * (π^2/(3*w^2) - 2*(π^2/(3*(↑(2*w:ℕ):ℝ)^2))) = 2/(center w)^2 := by
    unfold center LengthScale.a
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    push_cast
    field_simp
    ring
  have r : remnant (2*w) ≤ remnant w := by
    unfold remnant
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [exp_le_exp]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast (by omega : w ≤ 2*w))
      (neg_nonpos.mpr (by positivity))
  have v : 0 < 2*w := by omega
  rw [HarmonicLine.line hw,← e,abs_le]
  constructor <;> linarith only [r,bound hw,bound v,(HarmonicBounds.corrections hw).1,
    (HarmonicBounds.corrections v).1]

/-- The endpoint correction is one sided. The other error comes only
from nonzero transverse frequencies. -/
theorem expansion {w n : ℕ} (hw : 0 < w) (hn : 0 < n) (J : ℝ) :
    |U w J n - (RunRemainder.constant J + 2*n/(center w)^2 + 2/(n:ℝ) - 1/(3*(n:ℝ)^3))| ≤
    1/(5*(n:ℝ)^5) + n * remnant w := by
  have e := mul_le_mul_of_nonneg_left (modes hw) (Nat.cast_nonneg (α := ℝ) n)
  have a := (TailBarrier.sandwich hn)
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,abs_of_nonneg
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at e
  rw [exact_energy,abs_le,show 2*(n:ℝ)/(center w)^2 = n*(2/(center w)^2) by ring]
  constructor <;> linarith only [abs_le.mp e,a]

end Dipolar.RunExpansion
