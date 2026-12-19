module

public import Lattice.CrossKernelHalf

/-!
# Exact signed and absolute cross-temperature kernel integrals
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Continuum.SinhWindow
namespace Lattice.CrossKernel

def difference (a b t : ℝ) := (kernel a t-kernel b t)*|t|

theorem difference_even (a b t : ℝ) : difference a b (-t) = difference a b t := by
  simp only [difference,kernel_even,abs_neg]

theorem frullani_eq_difference (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    frullaniIntegrand a b t = difference a b t := by
  rw [difference,abs_of_pos ht,kernel_weight a ht.ne',kernel_weight b ht.ne',frullaniIntegrand,smul_eq_mul]
  field_simp [ht.ne']

theorem difference_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (difference a b) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), difference a b t) = log (b/a) := by
  obtain ⟨hi,he⟩ := half ha hb
  have heq : EqOn (frullaniIntegrand a b) (difference a b) (Ioi 0) := fun _ ht => frullani_eq_difference a b ht
  exact ⟨hi.congr_fun heq measurableSet_Ioi,(setIntegral_congr_fun measurableSet_Ioi heq).symm.trans he⟩

theorem difference_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (difference a b) := by
  have hp := (difference_half ha hb).1
  have hn : IntegrableOn (difference a b) (Iio 0) := by
    have h : IntegrableOn (difference a b) (Ioi (-(0:ℝ))) := by simpa only [neg_zero] using hp
    exact h.comp_neg_Iio.congr_fun (fun t _ => difference_even a b t) measurableSet_Iio
  have hc : IntegrableOn (difference a b) (Ici 0) := hp.congr_set_ae Ioi_ae_eq_Ici.symm
  have h := hn.union hc
  rwa [Iio_union_Ici,integrableOn_univ] at h

theorem integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => (kernel a t-kernel b t)*|t|) := difference_integrable ha hb

theorem integral_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ, (kernel a t-kernel b t)*|t|) = 2*log (b/a) := by
  change (∫ t : ℝ, difference a b t) = _
  have he := (difference_half ha hb).2
  have hn : (∫ t in Iic (0:ℝ), difference a b t) = log (b/a) := by
    have h := (integral_comp_neg_Ioi (0:ℝ) (difference a b)).symm
    simpa only [difference_even,neg_zero,he] using h
  rw [← integral_add_compl measurableSet_Ioi (difference_integrable ha hb),compl_Ioi,he,hn]
  ring

theorem integral_abs_ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t : ℝ, |t| * |kernel a t-kernel b t|) = 2*log (b/a) := by
  have hb := ha.trans_le hab
  have he : (fun t : ℝ => |t| * |kernel a t-kernel b t|) = difference a b := by
    funext t
    rw [abs_of_nonneg (sub_nonneg.mpr (kernel_antitone ha hab t)),difference,mul_comm]
  change (∫ t, (fun t => |t| * |kernel a t-kernel b t|) t) = _
  rw [he]
  exact integral_difference ha hb

theorem integral_abs_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ, |t| * |kernel a t-kernel b t|) = 2 * |log (b/a)| := by
  rcases le_total a b with hab|hba
  · rw [integral_abs_ordered ha hab,abs_of_nonneg (log_nonneg ((one_le_div ha).mpr hab))]
  · simp_rw [abs_sub_comm (kernel a _) (kernel b _)]
    rw [integral_abs_ordered hb hba,abs_of_nonpos (log_nonpos (by positivity) ((div_le_one ha).mpr hba)),
      log_div ha.ne' hb.ne',log_div hb.ne' ha.ne']
    ring

theorem integrable_abs_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => |t| * |kernel a t-kernel b t|) := by
  have h := (difference_integrable ha hb).abs
  simpa only [difference,abs_mul,abs_abs,mul_comm] using h

#print axioms integral_difference
#print axioms integral_abs_difference
#print axioms integrable_abs_difference

end Lattice.CrossKernel
