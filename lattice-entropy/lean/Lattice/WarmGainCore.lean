module

public import Lattice.MultiLoss

/-!
# Exterior origins of walks crossing a spatial boundary

The graph-line computation uses the exterior half of each local line.
The signed normal displacements are reversed in the resulting maximum.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.Band (Window finite)
open Continuum.GraphWindow (Patch foot)
open Continuum.GraphLayer (Layer width segment line)
open Continuum.SurfacePatch (base jac direction)
open Continuum.LocalFibres (Fits)
open Continuum.Directions (Sphere)
open Lattice.MultiLoss (exit mark maximum maximum_nonneg maximum_le le_maximum maximum_mem maximum_scale maximum_approx peak)
namespace Lattice.WarmGain

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {P : Patch U} {y : E} {t s R : ℝ}

theorem reversed_peak (V : Finset E) (u : Sphere E) :
    peak (V.image Neg.neg) u = maximum V (fun v => -⟪(u:E),v⟫_ℝ) := by
  unfold peak
  apply le_antisymm
  · refine maximum_le _ _ (maximum_nonneg _ _) ?_
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    rw [inner_neg_right]
    exact le_maximum V (fun v => -⟪(u:E),v⟫_ℝ) hv
  · refine maximum_le _ _ (maximum_nonneg _ _) ?_
    intro v hv
    rw [← inner_neg_right]
    exact le_maximum _ _ (Finset.mem_image_of_mem _ hv)

theorem line_gain (V : Finset E) (a : y ∈ base P) (p : 0 < t) (r : 0 < R)
    (w : ∀ v ∈ V, ‖v‖ ≤ R) (b : t*width P R ≤ P.r) :
    (∫ s in segment P R, mark Uᶜ (V.image (fun v => t • v)) (line P t y s)) =
      maximum V (fun v => -Continuum.GraphShift.slope P y v t) := by
  let f := fun v => -Continuum.GraphShift.slope P y v t
  let M := maximum V f
  have hM : 0 ≤ M := maximum_nonneg V f
  have W : 0 ≤ width P R := r.le.trans (Continuum.GraphShift.width_le P r.le)
  have M_le : M ≤ width P R := maximum_le _ _ W (fun v hv =>
    (neg_le_abs _).trans (Continuum.GraphShift.range a p (w v hv) b))
  have e : Ico 0 M ⊆ segment P R := by
    intro s h
    exact ⟨(neg_nonpos.mpr W).trans h.1,h.2.le.trans M_le⟩
  have g (s : ℝ) (k : s ∈ segment P R) :
      mark Uᶜ (V.image (fun v => t • v)) (line P t y s) =
        (Ico 0 M).indicator (fun _ => (1:ℝ)) s := by
    have z : line P t y s ∈ exit Uᶜ (V.image (fun v => t • v)) ↔ s ∈ Ico 0 M := by
      rw [MultiLoss.mem_scaled V,mem_Ico]
      simp only [mem_compl_iff,not_not,MultiLoss.line_zero a p r.le b k,not_lt]
      constructor
      · rintro ⟨h,v,hv,j⟩
        have q := (Continuum.GraphShift.side a p (w v hv) b k).mp j
        have l := le_maximum V f hv
        change -Continuum.GraphShift.slope P y v t ≤ M at l
        exact ⟨h,by linarith⟩
      rintro ⟨h,k'⟩
      rcases maximum_mem V f with i|⟨v,hv,j⟩
      · change M=0 at i
        linarith
      refine ⟨h,v,hv,?_⟩
      apply (Continuum.GraphShift.side a p (w v hv) b k).mpr
      change -Continuum.GraphShift.slope P y v t = M at j
      linarith
    simp [mark,indicator,z]
  calc
    _ = ∫ s in segment P R, (Ico 0 M).indicator (fun _ => (1:ℝ)) s :=
      setIntegral_congr_fun measurableSet_Icc g
    _ = _ := by
      rw [integral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico,
        inter_eq_left.mpr e,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ico,
        sub_zero,max_eq_left hM]

theorem fits [FiniteDimensional ℝ E] (P : Patch U) (V : Finset E) (p : 0 < t) (r : 0 < R)
    (w : ∀ v ∈ V, ‖v‖ ≤ R) (b : t*width P R ≤ P.r) :
    Fits P R t (mark Uᶜ (V.image (fun v => t • v))) (peak (V.image Neg.neg)) ((P.K:ℝ)*R^2*t) := by
  intro y a
  rw [line_gain V a p r w b]
  have j : 0 ≤ jac P (foot P.G y) := norm_nonneg _
  change |maximum V (fun v => -Continuum.GraphShift.slope P y v t) -
    jac P (foot P.G y)*peak (V.image Neg.neg) (direction P y)| ≤ _
  rw [reversed_peak,← maximum_scale V _ j]
  apply maximum_approx _ _ _ (by positivity)
  intro v hv
  rw [mul_neg,neg_sub_neg,abs_sub_comm]
  exact Continuum.GraphShift.quadratic a p (w v hv) b

end Lattice.WarmGain
