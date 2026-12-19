module

public import Dipolar.StaggeredSelection

/-!
# Separating the two lowest half-integer Fourier modes
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open Dipolar.Wave Dipolar.Periodization Dipolar.PhysicalMix
open scoped FourierTransform
namespace Dipolar.HalfModes

def axis (j : ℤ) := {p : Space | p.2 = j}
def pair := axis 0 ∪ axis (-1)
def left (n x : ℝ) := pulse n (x+1/2) * pulse n x
def main (n : ℝ) := ∫ x, left n x
def remainder (n : ℝ) := ∫ p in pairᶜ, density true n p ∂law true

theorem axis_measurable (j : ℤ) : MeasurableSet (axis j) :=
  measurable_snd (measurableSet_singleton _)

theorem measured : MeasurableSet pair := (axis_measurable _).union (axis_measurable _)

theorem fiber {n : ℝ} (hn : 0 < n) (j : ℤ) :
    Integrable (fun x => density true n (x,j)) := by
  have h := density_integrable true hn
  exact Measure.ae_count_iff.mp ((integrable_prod_iff' h.aestronglyMeasurable).mp h).1 j

theorem finite {n : ℝ} (hn : 0 < n) : Integrable (left n) := by
  unfold left
  simpa only [other,density,shift,ite_true,Int.cast_zero,add_zero] using fiber hn 0

theorem single {n : ℝ} (hn : 0 < n) (j : ℤ) :
    (∫ p in axis j, density true n p ∂law true) = ∫ x, density true n (x,j) := by
  rw [← integral_indicator (axis_measurable _),law,
    setIntegral_eq_integral_of_forall_compl_eq_zero,base,
    integral_prod _ ((density_integrable true hn).indicator (axis_measurable _))]
  · apply integral_congr_ae
    filter_upwards with x
    have a (k : ℤ) : (axis j).indicator (density true n) (x,k) =
        ({j} : Set ℤ).indicator (fun _ => density true n (x,j)) k := by
      by_cases b : k = j <;> simp [axis,b]
    simp_rw [a]
    rw [integral_indicator (measurableSet_singleton _)]
    simp only [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  · intro p h
    by_cases c : p ∈ axis j
    · rw [indicator_of_mem c]
      by_cases x : 0 < p.1
      · have y : other true p ≤ 0 := le_of_not_gt fun hy => h ⟨x,hy⟩
        rw [density,pulse_zero n y,zero_mul]
      · rw [density,pulse_zero n (le_of_not_gt x),mul_zero]
    · exact indicator_of_notMem c _

theorem split {n : ℝ} (hn : 0 < n) :
    scale * kernel true n = 2 * main n + remainder n := by
  have i : Integrable (density true n) (law true) := (density_integrable true hn).restrict
  rw [← density_integral true hn,← integral_add_compl measured i,remainder]
  congr 1
  have d : Disjoint (axis 0) (axis (-1)) := by
    rw [Set.disjoint_left]
    intro x u w
    exact absurd (u.symm.trans w) (by decide : (0:ℤ) ≠ -1)
  rw [pair,setIntegral_union d (axis_measurable _) i.integrableOn i.integrableOn,
    single hn,single hn,two_mul]
  congr 1
  · simp [main,left,density,other,shift]
  · rw [← integral_add_right_eq_self (fun x => density true n (x,-1)) (1/2)]
    unfold main
    apply integral_congr_ae
    filter_upwards with x
    have e : other true (x+1/2,-1) = x := by simp [other,shift];ring
    exact (congrArg (· * pulse n (x+1/2)) (congrArg (pulse n) e)).trans (mul_comm ..)

theorem decay : ∀ᵐ p ∂law true, p ∉ pair → ratio true p ≤ exp (-3*π) := by
  filter_upwards [ae_restrict_mem (μ := base) (region_measurable true)] with p hp
  rcases p with ⟨x,j⟩
  obtain ⟨a,b⟩ := hp
  intro h
  simp only [pair,axis,mem_union,mem_ofPred_eq,not_or] at h
  have d : 3/2 ≤ other true (x,j) + x := by
    simp only [other,shift,ite_true] at a b ⊢
    rcases le_or_gt 0 j with u|u
    · linarith only [a,show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega)]
    · linarith only [b,show (j:ℝ) ≤ -2 by exact_mod_cast (show j ≤ -2 by omega)]
  rw [ratio,exp_le_exp]
  change -(2*π) * (other true (x,j) + x) ≤ _
  nlinarith only [d,pi_pos]

theorem bound (n : ℕ) :
    0 ≤ remainder (n+1) ∧ remainder (n+1) ≤ scale * kernel true 1 * exp (-3*π)^n := by
  have z : Integrable (density true ((n:ℝ)+1)) (law true) :=
    (density_integrable true (by positivity : 0 < (n:ℝ)+1)).restrict
  have h : Integrable (density true 1) (law true) :=
    (density_integrable true (by norm_num : (0:ℝ)<1)).restrict
  refine ⟨integral_nonneg fun p => density_nonneg _ _ _,?_⟩
  rw [remainder,← integral_indicator measured.compl,← density_integral true (by norm_num : (0:ℝ)<1),
    ← integral_mul_const]
  apply integral_mono_ae (z.indicator measured.compl) (h.mul_const _)
  filter_upwards [decay,valid true] with p g v
  by_cases k : p ∈ pair
  · rw [indicator_of_notMem (notMem_compl_iff.mpr k)]
    exact mul_nonneg (density_nonneg ..) (by positivity)
  rw [indicator_of_mem (mem_compl k)]
  have e := density_factor true n p
  rw [amplitude,div_mul_eq_mul_div,div_left_inj₀ scale_pos.ne'] at e
  rw [← e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.2.1.le (g k) n) (density_nonneg ..)

end Dipolar.HalfModes
