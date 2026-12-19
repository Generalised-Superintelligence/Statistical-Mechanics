module

public import Dipolar.LineSeries

/-!
# Sharp line inequality for the actual inverse-cube interaction

The only dynamical hypotheses are an invertible probability-preserving
shift and a measurable spin. First-return integrability, the mixing
measure and equality for the physical sum are conclusions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.WallAverage Dipolar.WidthKernel
open Dipolar.Periodization Dipolar.PhysicalMix Dipolar.KernelBounds Dipolar.Moments
open Dipolar.LineSeries
namespace Dipolar.PhysicalLine

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem kac [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω} {W : Set Ω}
    (pres : MeasurePreserving T μ μ) (hw : MeasurableSet W) :
    Integrable (fun y => (returnTime T W y : ℝ)) (μ.restrict W) ∧
    (∫ y in W, (returnTime T W y : ℝ) ∂μ) = μ.real (⋃ j : ℕ, ((⇑T.symm)^[j]) ⁻¹' W) := by
  have mt : Measurable (fun y => (returnTime T W y : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_returnTime T.measurable hw)
  have nn : 0 ≤ᵐ[μ.restrict W] (fun y => (returnTime T W y : ℝ)) :=
    Eventually.of_forall fun _ => Nat.cast_nonneg _
  have id := integral_returnTime_eq_pastWall_mass T pres hw
  constructor
  · rw [← lintegral_ofReal_ne_top_iff_integrable mt.aestronglyMeasurable nn]
    simp_rw [ENNReal.ofReal_natCast,id]
    exact measure_ne_top _ _
  · rw [integral_eq_lintegral_of_nonneg_ae nn mt.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast,id,measureReal_def]

variable (alt : Bool) {h : Ω → ℕ}

def contribution (h : Ω → ℕ) (p : Space) (y : Ω) :=
  weight alt p * profile (ratio alt p) (h y)

theorem contribution_integrable (mh : Measurable h)
    (ih : Integrable (fun y => (h y:ℝ)) μ) :
    Integrable (uncurry (contribution alt h)) ((law alt).prod μ) := by
  have m : Measurable (uncurry (contribution alt h)) := by
    have w := weight_measurable alt
    have r := ratio_measurable alt
    unfold uncurry contribution profile
    fun_prop
  apply ((data alt).finite.mul_prod ih).mono' m.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (weighted_valid alt)] with t ht
  have b := profile_bounds ht.2.1 ht.2.2 (h t.2)
  rw [uncurry,contribution,Real.norm_of_nonneg (mul_nonneg ht.1.le b.1)]
  exact (mul_le_mul_of_nonneg_left b.2.2 ht.1.le).trans_eq (by ring)

theorem D_integrable [SFinite μ] (mh : Measurable h)
    (ih : Integrable (fun y => (h y:ℝ)) μ) :
    Integrable (fun y => D alt (h y)) μ :=
  (contribution_integrable alt mh ih).integral_prod_right

def reference (μ : Measure Ω) (h : Ω → ℕ) (p : Space) :=
  -2 * ∫ y, contribution alt h p y ∂μ

theorem reference_integral [SFinite μ] (mh : Measurable h)
    (ih : Integrable (fun y => (h y:ℝ)) μ) :
    (∫ p, reference alt μ h p ∂law alt) = -2 * ∫ y, D alt (h y) ∂μ := by
  unfold reference
  rw [integral_const_mul,integral_integral_swap (contribution_integrable alt mh ih)]
  rfl

variable [IsProbabilityMeasure μ] {T : Ω ≃ᵐ Ω} {s : Ω → Bool}

theorem pointwise (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    let h := returnTime T (wall T s)
    let ν := μ.restrict (wall T s)
    ∀ᵐ p ∂law alt, reference alt ν h p ≤ measured alt (correlation T s μ) p ∧
      (reference alt ν h p = measured alt (correlation T s μ) p ↔ Rigid T s μ) := by
  intro h ν
  filter_upwards [valid alt] with p hp
  have cmp := run_comparison pres T.measurableEmbedding ms hp.2.1 hp.2.2
  have eq : reference alt ν h p = amplitude alt p *
      (-2 / (1-ratio alt p)^2 * ∫ y in wall T s, profile (ratio alt p) (h y) ∂μ) := by
    unfold reference contribution weight ν
    rw [integral_const_mul]
    ring
  rw [eq,measured,mul_le_mul_iff_right₀ hp.1,mul_right_inj' hp.1.ne']
  exact cmp

def pairEnergy (T : Ω → Ω) (s : Ω → Bool) (μ : Measure Ω) :=
  ∑' n : ℕ, kernel alt (n+1) * correlation T s μ (n+1)

theorem sharp (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    let h := returnTime T (wall T s)
    let ref := -2 * ∫ y in wall T s, D alt (h y) ∂μ
    ref ≤ pairEnergy alt T s μ ∧ (ref = pairEnergy alt T s μ ↔ Rigid T s μ) := by
  intro h ref
  let ν := μ.restrict (wall T s)
  have hw : MeasurableSet (wall T s) := (measurableSet_eq_fun ms (ms.comp T.measurable)).compl
  have mh : Measurable h := measurable_returnTime T.measurable hw
  have ih := (kac pres hw).1
  have ir : Integrable (reference alt ν h) (law alt) :=
    (contribution_integrable alt mh ih).integral_prod_left.const_mul _
  have io := measured_integrable alt (correlation_bound T s μ)
  have r : ref = ∫ p, reference alt ν h p ∂law alt := (reference_integral alt mh ih).symm
  have o : pairEnergy alt T s μ = ∫ p, measured alt (correlation T s μ) p ∂law alt :=
    (measured_integral alt (correlation_bound T s μ)).symm
  rw [r,o]
  have cmp := pointwise alt pres ms
  refine ⟨integral_mono_ae ir io (cmp.mono fun _ hp => hp.1),?_,?_⟩
  · intro eq
    have g := io.sub ir
    have nn : 0 ≤ᵐ[law alt] (measured alt (correlation T s μ) - reference alt ν h) :=
      cmp.mono fun _ hp => sub_nonneg.mpr hp.1
    have same := (integral_eq_zero_iff_of_nonneg_ae nn g).mp
      (by simp only [Pi.sub_apply,integral_sub io ir,eq,sub_self])
    obtain ⟨p,hp,zp⟩ := (cmp.and same).exists
    exact hp.2.mp (sub_eq_zero.mp zp).symm
  · exact fun rigid => integral_congr_ae (cmp.mono fun _ hp => hp.2.mpr rigid)

end Dipolar.PhysicalLine
