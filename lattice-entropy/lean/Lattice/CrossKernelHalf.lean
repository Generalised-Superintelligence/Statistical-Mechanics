module

public import Lattice.CrossKernelWeight

/-!
# Frullani's integral for the difference of thermal windows

The positive-axis integrand is nonnegative when the rates are ordered.
Its finite-interval limit therefore proves integrability as well as the
value of the improper integral.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Topology
open Continuum.SinhWindow
namespace Lattice.CrossKernel

def frullaniIntegrand (a b t : ℝ) := t⁻¹ • (weight (a*t)-weight (b*t))

theorem frullani_nonneg {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    0 ≤ frullaniIntegrand a b t := by
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (weight_antitone (mul_pos ha ht) (mul_pos (ha.trans_le hab) ht)
      (mul_le_mul_of_nonneg_right hab ht.le)))

theorem frullani_interval {a b l r : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hr : 0 < r) :
    IntervalIntegrable (frullaniIntegrand a b) volume l r := by
  unfold frullaniIntegrand
  simp_rw [smul_sub]
  exact (Frullani.intervalIntegrable_inv_smul_comp_mul weight_locally_integrable hl hr ha).sub
    (Frullani.intervalIntegrable_inv_smul_comp_mul weight_locally_integrable hl hr hb)

theorem half_ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (frullaniIntegrand a b) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), frullaniIntegrand a b t) = log (b/a) := by
  have hb : 0 < b := ha.trans_le hab
  let F : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ atTop
  let lo (z : ℝ × ℝ) := if 0 < z.1 then z.1 else 1
  have hlo (z : ℝ × ℝ) : 0 < lo z := by unfold lo; split <;> positivity
  have hloeq : lo =ᶠ[F] Prod.fst := by
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)
      (univ_mem : (Set.univ : Set ℝ) ∈ atTop)] with z hz
    exact ite_eq_left hz.1
  have tendLo : Tendsto lo F (𝓝 0) :=
    (tendsto_fst.mono_right nhdsWithin_le_nhds).congr' hloeq.symm
  have hcover : AECover (volume.restrict (Ioi (0:ℝ))) F (fun z : ℝ × ℝ => Ioc (lo z) z.2) :=
    (aecover_Ioi_of_Ioi tendLo).inter (aecover_Iic tendsto_snd)
  have hfi (z : ℝ × ℝ) : IntegrableOn (frullaniIntegrand a b) (Ioc (lo z) z.2)
      (volume.restrict (Ioi 0)) := by
    by_cases hz : lo z ≤ z.2
    · exact ((frullani_interval ha hb (hlo z) ((hlo z).trans_le hz)).1).restrict
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hz)]
      exact integrableOn_empty
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] frullaniIntegrand a b :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => frullani_nonneg ha hab ht)
  have hl := Frullani.tendsto_intervalIntegral weight_locally_integrable ha hb weight_zero_limit weight_infty_limit
  have ht : Tendsto (fun z : ℝ × ℝ => ∫ t in Ioc (lo z) z.2, frullaniIntegrand a b t ∂(volume.restrict (Ioi 0)))
      F (𝓝 (log (b/a))) := by
    have hl' : Tendsto (fun z : ℝ × ℝ => ∫ t in z.1..z.2, frullaniIntegrand a b t)
        F (𝓝 (log (b/a))) := by
      simpa only [frullaniIntegrand,sub_zero,smul_eq_mul,mul_one] using hl
    refine hl'.congr' ?_
    filter_upwards [hloeq,prod_mem_prod
      (nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)))
      (eventually_ge_atTop (1:ℝ))] with z hz hw
    have hle : z.1 ≤ z.2 := hw.1.le.trans hw.2
    have hp : 0 < z.1 := hz ▸ hlo z
    have hsub : Ioc z.1 z.2 ⊆ Ioi (0:ℝ) := fun t ht => hp.trans ht.1
    rw [hz,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub,intervalIntegral.integral_of_le hle]
  have hi := hcover.integrable_of_integral_tendsto_of_nonneg_ae (log (b/a)) hfi hn ht
  exact ⟨hi,hcover.integral_eq_of_tendsto (log (b/a)) hi ht⟩

theorem half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (frullaniIntegrand a b) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), frullaniIntegrand a b t) = log (b/a) := by
  rcases le_total a b with hab|hba
  · exact half_ordered ha hab
  · obtain ⟨hi,he⟩ := half_ordered hb hba
    have hfun : frullaniIntegrand a b = fun t => -(frullaniIntegrand b a t) := by
      funext t
      simp only [frullaniIntegrand,smul_eq_mul]
      ring
    rw [hfun,integral_neg,he,log_div ha.ne' hb.ne',log_div hb.ne' ha.ne']
    exact ⟨hi.neg,by ring⟩

#print axioms half

end Lattice.CrossKernel
