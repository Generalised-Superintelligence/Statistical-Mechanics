module

public import Dipolar.Torus
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Positive finite-volume spectral densities

For any normalized positive definite correlation C and finite window B,
the Fourier polynomial obtained from the pairs in B is a probability
density. Its a-th moment is C(a) times the fraction of the window that
survives translation by a.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Lattice.Symbol
open Dipolar.PlaneKernel Dipolar.Torus
namespace Dipolar.SpectralDensity

structure Correlation (C : Site → ℝ) : Prop where
  zero : C 0 = 1
  even : ∀ a, C (-a) = C a
  positive : ∀ (B : Finset Site) (v : Site → ℝ),
    0 ≤ ∑ i ∈ B, ∑ j ∈ B, C (j-i) * (v j * v i)

def pairs (B : Finset Site) (a : Site) := (B.filter fun i => a+i ∈ B).card
def window (C : Site → ℝ) (B : Finset Site) (t : Space) :=
  (∑ i ∈ B, ∑ j ∈ B, C (j-i) * mode (j-i) t) / (B.card:ℝ)

variable {C : Site → ℝ} {B : Finset Site}

theorem nonnegative (c : Correlation C) (B : Finset Site) (t : Space) : 0 ≤ window C B t := by
  unfold window
  refine div_nonneg ?_ (by positivity)
  simp only [real_difference,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (c.positive B (fun a => (wave a t).re)) (c.positive B (fun a => (wave a t).im))

theorem continuous (C : Site → ℝ) (B : Finset Site) : Continuous (window C B) := by
  unfold window
  exact (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (Torus.continuous _)).div_const _

def matchSum (C : Site → ℝ) (B : Finset Site) (a : Site) :=
  ∑ i ∈ B, ∑ j ∈ B, C (j-i) * (if j-i = a then 1 else 0)

theorem match_neg (c : Correlation C) (B : Finset Site) (a : Site) :
    matchSum C B (-a) = matchSum C B a := by
  rw [matchSum,matchSum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_sub j i,c.even]
  simp only [neg_inj]

theorem match_eq (C : Site → ℝ) (B : Finset Site) (a : Site) :
    matchSum C B a = pairs B a * C a := by
  have e (i : Site) : (∑ j ∈ B, C (j-i) * (if j-i = a then 1 else 0)) =
      if a+i ∈ B then C a else 0 := by
    simp only [sub_eq_iff_eq_add,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',add_sub_cancel_right]
  simp_rw [matchSum,e,← Finset.sum_filter]
  simp [pairs]

theorem moment (c : Correlation C) (B : Finset Site) (a : Site) :
    (∫ t, window C B t * mode a t) = ((pairs B a:ℝ) / B.card) * C a := by
  have i (u v : Site) : Integrable (fun t => C (v-u) * mode (v-u) t * mode a t) :=
    ((continuous_const.mul (Torus.continuous (v-u))).mul (Torus.continuous a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [window,div_mul_eq_mul_div,Finset.sum_mul]
  rw [integral_div,integral_finsetSum B (fun u _ => integrable_finsetSum _ (fun v _ => i u v))]
  simp_rw [integral_finsetSum B (fun v _ => i _ v)]
  have f (u v : Site) :
      (∫ t, C (v-u) * mode (v-u) t * mode a t) =
      (C (v-u) * (if v-u = -a then 1 else 0) + C (v-u) * (if v-u = a then 1 else 0)) / 2 := by
    simp only [mul_assoc]
    simp_rw [mul_comm (mode (v-u) _) (mode a _)]
    rw [integral_const_mul,orthogonal_product]
    ring
  simp_rw [f,← Finset.sum_div,Finset.sum_add_distrib]
  change ((matchSum C B (-a) + matchSum C B a) / 2) / (B.card:ℝ) = _
  rw [match_neg c,match_eq]
  ring

theorem mass (c : Correlation C) (p : B.Nonempty) : ∫ t, window C B t = 1 := by
  have r : pairs B 0 = B.card := by simp [pairs]
  simpa only [mode_zero,mul_one,r,c.zero,div_self (by exact_mod_cast p.card_pos.ne' :
    (B.card:ℝ) ≠ 0)] using moment c B 0

def law (c : Correlation C) (p : B.Nonempty) : ProbabilityMeasure Space :=
  ⟨volume.withDensity (fun t => ENNReal.ofReal (window C B t)),⟨by
    have i : Integrable (window C B) := (continuous C B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall (nonnegative c B)),
      mass c p,ENNReal.ofReal_one]⟩⟩

theorem law_moment (c : Correlation C) (p : B.Nonempty) (a : Site) :
    (∫ t, mode a t ∂(law c p : Measure Space)) = ((pairs B a:ℝ) / B.card) * C a := by
  change (∫ t, mode a t ∂volume.withDensity (fun t => ENNReal.ofReal (window C B t))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (continuous C B).measurable.ennreal_ofReal
    (Eventually.of_forall fun t => ENNReal.ofReal_lt_top),← moment c]
  simp only [ENNReal.toReal_ofReal (nonnegative c B _),smul_eq_mul]

end Dipolar.SpectralDensity
