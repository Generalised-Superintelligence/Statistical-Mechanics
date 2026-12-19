module

public import Continuum.GraphAtlas

/-!
# Integration along graph fibres without choosing coordinates on a hyperplane
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Function (uncurry)
namespace Continuum.HeightIntegral

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (G : Graph E) {f : E → ℝ}

def strip := G.g ⁻¹' Icc 0 1

omit [FiniteDimensional ℝ E] in
theorem measurable : MeasurableSet (strip G) :=
  measurableSet_Icc.preimage G.continuous.measurable

def moving (f : E → ℝ) (x : E) (s : ℝ) :=
  (Icc (G.g x - 1) (G.g x)).indicator (fun _ => f x) s

omit [FiniteDimensional ℝ E] in
theorem measurable_moving (h : Measurable f) : Measurable (uncurry (moving G f)) := by
  have q : Measurable (fun p : E × ℝ => G.g p.1) := G.continuous.measurable.comp measurable_fst
  let V := {p : E × ℝ | G.g p.1 - 1 ≤ p.2} ∩ {p | p.2 ≤ G.g p.1}
  have t : MeasurableSet V := (measurableSet_le (q.sub_const _) measurable_snd).inter
    (measurableSet_le measurable_snd q)
  have e : uncurry (moving G f) = V.indicator (fun p : E × ℝ => f p.1) := by
    ext p
    simp [moving,V,indicator,uncurry]
  rw [e]
  exact (h.comp measurable_fst).indicator t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem line (f : E → ℝ) (x : E) : ∫ s, moving G f x s = f x := by
  unfold moving
  rw [integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith),sub_sub_cancel,one_smul]

theorem integrable (m : Measurable f) (h : Integrable f) :
    Integrable (uncurry (moving G f)) ((volume : Measure E).prod (volume : Measure ℝ)) := by
  rw [integrable_prod_iff (measurable_moving G m).aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun x => ?_
    change Integrable ((Icc (G.g x-1) (G.g x)).indicator fun _ => f x)
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have e (x : E) : ∫ s, ‖uncurry (moving G f) (x,s)‖ = ‖f x‖ := by
    simpa only [uncurry,moving,norm_indicator_eq_indicator_norm] using
      line G (fun x => ‖f x‖) x
  simp only [e]
  exact h.norm

theorem shear (m : Measurable f) (h : Integrable f) :
    Integrable (uncurry fun x s => moving G f (x+s • G.e) s)
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
  have k := integrable G m h
  have d := (integrable_prod_iff' k.aestronglyMeasurable).mp k
  have w : Measurable (uncurry fun (x:E) (s:ℝ) => moving G f (x+s • G.e) s) :=
    (measurable_moving G m).comp (show Measurable (fun p : E × ℝ => (p.1+p.2 • G.e,p.2)) by fun_prop)
  rw [integrable_prod_iff' w.aestronglyMeasurable]
  refine ⟨d.1.mono fun s a => a.comp_add_right (s • G.e),?_⟩
  have e (s : ℝ) :
      ∫ x, ‖moving G f (x+s • G.e) s‖ = ∫ x, ‖moving G f x s‖ :=
    integral_add_right_eq_self (fun x => ‖moving G f x s‖) _
  change Integrable (fun s : ℝ => ∫ x, ‖moving G f (x+s • G.e) s‖)
  simp only [e]
  exact d.2

def fibres (f : E → ℝ) := (strip G).indicator (fun y => ∫ s : ℝ, f (foot G y + s • G.e))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem translate (f : E → ℝ) (y : E) :
    fibres G f y = ∫ s : ℝ, moving G f (y+s • G.e) s := by
  have e (s : ℝ) : s ∈ Icc (G.g (y+s • G.e)-1) (G.g (y+s • G.e)) ↔ y ∈ strip G := by
    rw [G.height,strip,mem_preimage,mem_Icc,mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  by_cases h : y ∈ strip G
  · rw [fibres,indicator_of_mem h]
    have q : (fun s : ℝ => moving G f (y+s • G.e) s) =
        (fun s : ℝ => f (foot G y + (s+G.g y) • G.e)) := by
      funext s
      rw [moving,indicator_of_mem ((e s).mpr h),foot,add_assoc,← add_smul,
        show -G.g y + (s+G.g y) = s by ring]
    rw [q]
    exact (integral_add_right_eq_self (fun s : ℝ => f (foot G y+s • G.e)) (G.g y)).symm
  have q (s : ℝ) : moving G f (y+s • G.e) s = 0 :=
    indicator_of_notMem (mt (e s).mp h) _
  simp only [fibres,indicator_of_notMem h,q,integral_zero]

theorem along (m : Measurable f) (h : Integrable f) :
    Integrable (fibres G f) ∧ ∫ y, fibres G f y = ∫ y, f y := by
  have k := shear G m h
  have w := integrable G m h
  have e (s : ℝ) :
      ∫ x, moving G f (x+s • G.e) s = ∫ x, moving G f x s :=
    integral_add_right_eq_self (fun x => moving G f x s) _
  have q : fibres G f = (fun x => ∫ s : ℝ, moving G f (x+s • G.e) s) :=
    funext (translate G f)
  rw [q]
  refine ⟨k.integral_prod_left,?_⟩
  rw [integral_integral_swap k]
  simp only [e]
  rw [← integral_integral_swap w]
  simp only [line]

end Continuum.HeightIntegral
