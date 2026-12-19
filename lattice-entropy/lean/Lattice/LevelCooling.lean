module

public import Lattice.LevelCoolingCore

@[expose] public section
noncomputable section

open MeasureTheory Set Real UnitAddTorus
open scoped Classical Lattice.Symbol Lattice.Angular
open Continuum.ThresholdBand
namespace Lattice.LevelCooling

def tail (T s : ℝ) : ℝ := exp (-|s| / T)

theorem tail_range {T : ℝ} (hT : 0 < T) (s : ℝ) : tail T s ∈ Icc (0:ℝ) 1 := by
  refine ⟨(exp_pos _).le, ?_⟩
  unfold tail
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hT.le)

theorem tail_integrable {T : ℝ} (hT : 0 < T) : Integrable (tail T) := by
  have h₁ : IntegrableOn (tail T) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := T⁻¹) (inv_pos.mpr hT) 0).congr_fun ?_ measurableSet_Iic
    intro s hs
    change exp (T⁻¹*s) = tail T s
    unfold tail
    rw [abs_of_nonpos hs]
    congr 1
    ring
  have h₂ : IntegrableOn (tail T) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -T⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hT)) 0).congr_fun ?_ measurableSet_Ioi
    intro s hs
    change exp (-T⁻¹*s) = tail T s
    unfold tail
    rw [abs_of_nonneg hs.le]
    congr 1
    ring
  have h := h₁.union h₂
  rw [Iic_union_Ioi, integrableOn_univ] at h
  exact h

theorem tail_integral {T : ℝ} (hT : 0 < T) : (∫ s, tail T s) = 2*T := by
  have e : tail T = fun s => exp ((-T⁻¹)*|s|) := by
    funext s
    unfold tail
    congr 1
    ring
  rw [e, integral_comp_abs (f := fun s => exp ((-T⁻¹)*s)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hT)) 0]
  simp

theorem tail_le {K T s : ℝ} (hT : 0 < T) (hs : 1 ≤ K*|s|) :
    tail T s ≤ K*T := by
  have hpos : 0 < |s| := lt_of_le_of_ne (abs_nonneg _) (by
    intro h; rw [← h,mul_zero] at hs; norm_num at hs)
  rw [tail,neg_div,exp_neg]
  calc
    _ ≤ (|s|/T)⁻¹ := (inv_le_inv₀ (exp_pos _) (div_pos hpos hT)).mpr
      (by linarith [Real.add_one_le_exp (|s|/T)])
    _ = T/|s| := inv_div ..
    _ ≤ K*T := (div_le_iff₀ hpos).mpr (by
      have h := mul_le_mul_of_nonneg_left hs hT.le
      nlinarith)

/-- The logistic occupation differs from the cold step at most by its
exponential tail on either side of the threshold. -/
theorem scalar_error {s T : ℝ} (_hT : 0 < T) :
    |(1+exp (s/T))⁻¹ - (if s<0 then 1 else 0)| ≤ tail T s := by
  have hpos := exp_pos (s/T)
  have hp : 0 < 1+exp (s/T) := by positivity
  by_cases hs : s < 0
  · rw [ite_eq_left hs,abs_of_nonpos,neg_sub,tail,abs_of_nonpos hs.le,neg_neg]
    · calc
        _ = exp (s/T)/(1+exp (s/T)) := by field_simp; ring
        _ ≤ _ := div_le_self hpos.le (by linarith)
    · apply sub_nonpos.mpr
      simpa using (inv_le_inv₀ hp zero_lt_one).mpr (by linarith)
  · rw [ite_eq_right hs, sub_zero, abs_of_nonneg (inv_nonneg.mpr hp.le),tail,
      abs_of_nonneg (le_of_not_gt hs), neg_div, exp_neg]
    exact (inv_le_inv₀ hp hpos).mpr (by linarith)

variable {d : Type*} [Fintype d]
  {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)}
  {g : UnitAddTorus d → ℝ} {K r : ℝ}

variable (a : Chart volume σ S g (ThresholdVariance.shift g) K r)

theorem tail_measurable (T : ℝ) : Measurable (tail T) := by unfold tail; fun_prop

include a in
omit [IsFiniteMeasure σ] in
theorem tail_on_torus_integrable {T : ℝ} (hT : 0 < T) : Integrable (fun z => tail T (g z)) := by
  apply (integrable_const (1:ℝ)).mono' ((tail_measurable T).comp a.regular).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    change ‖tail T (g z)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (tail_range hT _).1]
    exact (tail_range hT _).2

theorem tail_volume (hK : 2 ≤ K) {T : ℝ} (hT : 0 < T) :
    (∫ z, tail T (g z)) ≤ constant a * T := by
  have hb : ∀ᵐ z ∂a.outside, tail T (g z) ≤ K*T :=
    (outside_level a hK).mono fun z hz => tail_le hT hz
  have h := test_bound a hK (tail_measurable T) (tail_range hT) (tail_integrable hT) hb
  rw [tail_integral hT] at h
  unfold constant
  linarith

def cold (g : UnitAddTorus d → ℝ) : UnitAddTorus d → ℝ :=
  {z | g z < 0}.indicator (fun _ => 1)

include a in
omit [IsFiniteMeasure σ] in
theorem cold_admissible : Symbol.Occupation (cold g) :=
  Symbol.sea (measurableSet_lt a.regular measurable_const)

def distance (g : UnitAddTorus d → ℝ) (T : ℝ) (z : UnitAddTorus d) :=
  |FermiDirac.fermi g T z - cold g z|

omit [Fintype d] in
theorem distance_pointwise {T : ℝ} (hT : 0 < T) (z : UnitAddTorus d) :
    distance g T z ≤ tail T (g z) := by
  simpa [distance,cold,FermiDirac.fermi,Set.indicator_apply] using
    scalar_error (s := g z) hT

include a in
omit [IsFiniteMeasure σ] in
theorem distance_integrable {T : ℝ} (hT : 0 < T) : Integrable (distance g T) :=
  ((FermiDirac.admissible a hT).integral.sub (cold_admissible a).integral).abs

/-- The chart forces the torus occupation to approach its cold indicator
in L¹ at a rate linear in the temperature. -/
theorem distance_bound (hK : 2 ≤ K) {T : ℝ} (hT : 0 < T) :
    (∫ z, distance g T z) ≤ constant a * T := by
  exact (integral_mono (distance_integrable a hT) (tail_on_torus_integrable a hT)
    (distance_pointwise hT)).trans (tail_volume a hK hT)

include a in
omit [IsFiniteMeasure σ] in
theorem variance_pointwise {T : ℝ} (hT : 0 < T) (z : UnitAddTorus d) :
    FermiDirac.fermi g T z * (1-FermiDirac.fermi g T z) ≤ distance g T z := by
  let b := FermiDirac.fermi g T z
  have hb := (FermiDirac.admissible a hT).bounds z
  by_cases hz : g z < 0
  · unfold distance cold
    rw [Set.indicator_of_mem hz]
    change b*(1-b) ≤ |b-1|
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2),neg_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hb.2) hb.2
  · unfold distance cold
    rw [Set.indicator_of_notMem hz]
    change b*(1-b) ≤ |b-0|
    rw [sub_zero,abs_of_nonneg hb.1]
    exact mul_le_of_le_one_right hb.1 (by linarith [hb.1])

include a in
omit [IsFiniteMeasure σ] in
theorem variance_integrable {T : ℝ} (hT : 0 < T) :
    Integrable (fun z => FermiDirac.fermi g T z * (1-FermiDirac.fermi g T z)) := by
  let b := FermiDirac.fermi g T
  have hb := FermiDirac.admissible a hT
  have h : Integrable (fun z => b z-b z^2) := hb.integral.sub hb.square
  convert h using 1
  funext z
  dsimp [b]
  ring

theorem variance_bound (hK : 2 ≤ K) {T : ℝ} (hT : 0 < T) :
    (∫ z, FermiDirac.fermi g T z * (1-FermiDirac.fermi g T z)) ≤ constant a * T := by
  exact (integral_mono (variance_integrable a hT) (distance_integrable a hT)
    (variance_pointwise a hT)).trans (distance_bound a hK hT)

end Lattice.LevelCooling
