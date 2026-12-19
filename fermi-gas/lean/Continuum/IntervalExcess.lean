module

public import Continuum.BallProjection

/-!
# A uniform bound and the one-dimensional interval constant
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.GraphWindow (Smooth)
open Continuum.Band (Window Dom finite)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.Rectangles (box)
open Continuum.WidthOperator (Valid)
open Continuum.SlabLimit (Law sectionBox)
open Continuum.CountKernel (unitMass)
open Continuum.FourierRows (wave phase)
open Continuum.SectionCoordinates (Plane split preserves)
open Continuum.Cylinder (product interval base)
open Continuum.RoundWindow (reference)
open Continuum.Dilation (leave loss)
open Continuum.ProjectedArea (half)
open Continuum.BallChord (band radius)
open Continuum.PlaneMask (mask)
namespace Continuum.IntervalExcess

variable {α L t : ℝ} {n : ℕ}

def line (α t : ℝ) := value α (interval t) (reference ℝ)

def constant (α : ℝ) := ExcessLimit.coefficient α (reference ℝ) (reference ℝ) 0

theorem region (p : 0 < t) :
    (scale (reference ℝ) t).region = Ioo (-t) t := by
  ext s
  change s ∈ t • ball (0:ℝ) 1 ↔ _
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne',smul_eq_mul,inv_mul_eq_div,mem_ball,
    dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos p,div_lt_one p,abs_lt]
  rfl

theorem translate (l : 0 < L) :
    (Band.move (scale (reference ℝ) (L/2)) (L/2)).region = Ioo 0 L := by
  ext x
  change x-L/2 ∈ (scale (reference ℝ) (L/2)).region ↔ _
  rw [region (half_pos l),mem_Ioo,mem_Ioo]
  constructor <;> rintro ⟨j,k⟩ <;> constructor <;> linarith

theorem equality (p : 0 < α) (l : 0 < L) :
    line α L = ExcessLimit.normalized α (reference ℝ) (reference ℝ) 0 (L/2) := by
  rw [ExcessLimit.normalized,pow_zero,div_one,
    ← ScalarChange.dilation (half_pos l).ne' p,← TraceExcess.move p _ _ (L/2)]
  apply TraceModulus.agrees p (interval L)
  rw [translate l,Measure.real,measure_symmDiff_eq_zero_iff.mpr
    (show (interval L).region =ᵐ[volume] Ioo 0 L from Ioo_ae_eq_Ico.symm),ENNReal.toReal_zero]

theorem limit (p : 0 < α) : Tendsto (line α) atTop (𝓝 (constant α)) := by
  have d : Module.finrank ℝ ℝ = 0+1 := by simp
  have s := RoundWindow.smooth (E:=ℝ)
  have j : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  apply ((ExcessLimit.limit p (D:=reference ℝ) (Γ:=reference ℝ) s s d).comp j).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t l using (equality p l).symm

theorem bounded (p : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |line α t| ≤ M := by
  obtain ⟨B,h⟩ := eventually_atTop.1 ((limit p).abs.eventually
    (gt_mem_nhds (lt_add_one |constant α|)))
  obtain ⟨C,c,f⟩ := TraceModulus.bounded (interval B) (reference ℝ) p
  refine ⟨max C (|constant α|+1),c.trans (le_max_left _ _),fun t => ?_⟩
  rcases le_total B t with e|e
  · exact (le_of_lt (h t e)).trans (le_max_right _ _)
  have w := f (X:=interval t) (fun _ i => ⟨i.1,i.2.trans_le e⟩) (r:=1) le_rfl
  have g : scale (reference ℝ) 1 = reference ℝ := by simp [scale,reference]
  rw [g,one_pow,mul_one] at w
  exact w.trans (le_max_left _ _)

theorem continuous (p : 0 < α) : Continuous (line α) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let u : Sphere ℝ := ⟨1,by simp⟩
  let f := fun t => PlaneMask.energy α (reference ℝ) (interval (a+1)) u (-t)
  have j : Continuous f := (PlaneMask.continuous p _ _).comp
    (continuous_const.prodMk continuous_id.neg)
  apply j.continuousAt.congr
  filter_upwards [gt_mem_nhds (lt_add_one a)] with t h
  have e : mask (interval (a+1)) u (-t) = interval t := by
    apply Rectangles.ext
    intro x
    change x ∈ Ico 0 (a+1) ∧ ⟪(1:ℝ),x⟫_ℝ + -t < 0 ↔ x ∈ Ico 0 t
    simp only [Real.inner_apply,mem_Ico]
    exact ⟨fun k => ⟨k.1.1,by linarith [k.2]⟩,fun k => ⟨⟨k.1,k.2.trans h⟩,by linarith [k.2]⟩⟩
  change value α _ _ = line α t
  rw [e]
  rfl

theorem chord (p : 0 < α) (L : ℝ) {y : Plane n}
    (j : y ∈ (reference (Plane n)).region) :
    value α (interval L) (band y) = line α (L*radius y) := by
  have h := BallChord.positive j
  have a : band y = scale (reference ℝ) (radius y) := by
    apply Rectangles.ext
    intro s
    rw [region h]
    rfl
  have e : scale (interval L) (radius y) = interval (L*radius y) := by
    apply Rectangles.ext
    intro s
    change s ∈ radius y • Ico (0:ℝ) L ↔ s ∈ Ico 0 _
    rw [mem_smul_set_iff_inv_smul_mem₀ h.ne',smul_eq_mul,inv_mul_eq_div,
      mem_Ico,mem_Ico,div_lt_iff₀ h,le_div_iff₀ h,zero_mul]
  rw [a,← ScalarChange.dilation h.ne' p,e,line]

end Continuum.IntervalExcess
