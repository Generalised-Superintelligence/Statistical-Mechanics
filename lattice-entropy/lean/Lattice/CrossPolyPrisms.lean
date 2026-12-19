module

public import Lattice.CrossPolyLocal

/-!
# Exit and gain intervals in the oriented face coordinate
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Continuum.GraphWindow (Graph foot)
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {U : Set (E d)} (C : Cover U)

def cut (U : Set (E d)) (inside : Bool) := if inside then U else Uᶜ

def peakWidth (i : Orientation C) (V : Finset (E d)) (inside : Bool) : ℝ :=
  if inside then MultiLoss.peak V (direction C i)
  else MultiLoss.peak (V.image Neg.neg) (direction C i)

def heights (i : Orientation C) (V : Finset (E d)) (t : ℝ) (inside : Bool) : Set ℝ :=
  if inside then Ico (-t*peakWidth C i V true) 0 else Ico 0 (t*peakWidth C i V false)

def slab (i : Orientation C) (V : Finset (E d)) (t : ℝ) (inside : Bool) : Set (E d) :=
  prism C i (heights C i V t inside)

theorem peakWidth_nonneg (i : Orientation C) (V : Finset (E d)) (inside : Bool) :
    0 ≤ peakWidth C i V inside := by
  cases inside <;> simp only [peakWidth,Bool.false_eq_true,ite_false,ite_true] <;>
    exact MultiLoss.maximum_nonneg _ _

theorem peakWidth_le (i : Orientation C) (V : Finset (E d)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v ∈ V, ‖v‖ ≤ R) (inside : Bool) : peakWidth C i V inside ≤ R := by
  cases inside
  · simp only [peakWidth,Bool.false_eq_true,ite_false]
    apply MultiLoss.maximum_le _ _ hR
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact (le_abs_self _).trans ((Continuum.Directions.projection _ _).trans (by rw [norm_neg]; exact h v hv))
  · simp only [peakWidth,ite_true]
    apply MultiLoss.maximum_le _ _ hR
    exact fun v hv => (le_abs_self _).trans ((Continuum.Directions.projection _ _).trans (h v hv))

theorem heights_measurable (i : Orientation C) (V : Finset (E d)) (t : ℝ) (inside : Bool) :
    MeasurableSet (heights C i V t inside) := by
  cases inside <;> simp [heights,measurableSet_Ico]

theorem heights_bounded (i : Orientation C) (V : Finset (E d)) (t : ℝ) (inside : Bool) :
    Bornology.IsBounded (heights C i V t inside) := by
  cases inside
  · exact isBounded_Ico (0:ℝ) (t*peakWidth C i V false)
  · exact isBounded_Ico (-t*peakWidth C i V true) (0:ℝ)

theorem heights_bound (i : Orientation C) (V : Finset (E d)) {t R : ℝ} (ht : 0 ≤ t)
    (hR : 0 ≤ R) (h : ∀ v ∈ V, ‖v‖ ≤ R) {s : ℝ} {inside : Bool}
    (hs : s ∈ heights C i V t inside) : |s| ≤ t*R := by
  have e := mul_le_mul_of_nonneg_left (peakWidth_le C i V hR h inside) ht
  cases inside
  · change 0 ≤ s ∧ s < t*peakWidth C i V false at hs
    rw [abs_of_nonneg hs.1]
    exact hs.2.le.trans e
  · change -t*peakWidth C i V true ≤ s ∧ s < 0 at hs
    rw [abs_of_neg hs.2]
    linarith [hs.1,e]

theorem heights_volume (i : Orientation C) (V : Finset (E d)) {t : ℝ} (ht : 0 ≤ t)
    (inside : Bool) : volume.real (heights C i V t inside) = t*peakWidth C i V inside := by
  have h := mul_nonneg ht (peakWidth_nonneg C i V inside)
  cases inside
  · change volume.real (Ico 0 (t*peakWidth C i V false)) = _
    rw [Real.volume_real_Ico,sub_zero,max_eq_left h]
  · change volume.real (Ico (-t*peakWidth C i V true) 0) = _
    rw [Real.volume_real_Ico,zero_sub,neg_mul,neg_neg,max_eq_left h]

theorem slab_measurable (i : Orientation C) (V : Finset (E d)) (t : ℝ) (inside : Bool) :
    MeasurableSet (slab C i V t inside) :=
  prism_measurable C i (heights_measurable C i V t inside)

theorem slab_finite (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (i : Orientation C) (V : Finset (E d)) (t : ℝ) (inside : Bool) :
    volume (slab C i V t inside) < ⊤ :=
  prism_finite C op bnd i (heights_bounded C i V t inside)

theorem slab_volume (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (i : Orientation C) (V : Finset (E d)) {t : ℝ} (ht : 0 ≤ t) (inside : Bool) :
    volume.real (slab C i V t inside) =
      t*peakWidth C i V inside*volume.real (base C i) := by
  rw [slab,prism_volume C op bnd i (heights_measurable C i V t inside)
    (heights_bounded C i V t inside),heights_volume C i V ht inside]

theorem affine_shift (i : Orientation C) (x v : E d) (t : ℝ) :
    (graph C i).g (x+t • v) = (graph C i).g x+t*⟪normal C i,v⟫_ℝ := by
  change ⟪normal C i,x+t • v⟫_ℝ-level C i = ⟪normal C i,x⟫_ℝ-level C i+_
  rw [inner_add_right,real_inner_smul_right]
  ring

theorem mem_scaled {D : Set (E d)} (V : Finset (E d)) (t : ℝ) (x : E d) :
    x ∈ MultiLoss.exit D (V.image (fun v => t • v)) ↔ x ∈ D ∧ ∃ v ∈ V, x+t • v ∉ D := by
  constructor
  · rintro ⟨a,v,hv,b⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨a,w,hw,b⟩
  · rintro ⟨a,v,hv,b⟩
    exact ⟨a,t • v,Finset.mem_image_of_mem _ hv,b⟩

theorem local_exit_iff (i : Orientation C) {x : E d} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (V : Finset (E d)) (hv : ∀ v ∈ V, x+t • v ∈ ball x r)
    (shape : agrees C i x r) (inside : Bool) :
    x ∈ MultiLoss.exit (cut U inside) (V.image (fun v => t • v)) ↔
      (graph C i).g x ∈ heights C i V t inside := by
  let G := graph C i
  cases inside
  · change x ∈ MultiLoss.exit Uᶜ (V.image (fun v => t • v)) ↔
      G.g x ∈ Ico 0 (t*peakWidth C i V false)
    rw [mem_scaled (D:=Uᶜ) V t x,mem_Ico]
    change (x ∉ U ∧ ∃ v ∈ V, x+t • v ∉ Uᶜ) ↔ _
    -- The exterior cut is the closed complementary half-space.
    have base : x ∉ U ↔ 0 ≤ G.g x :=
      (not_congr (shape x (mem_ball_self hr))).trans not_lt
    rw [base]
    constructor
    · rintro ⟨h,v,hv',hmem⟩
      have vm : x+t • v ∈ U := by simpa only [mem_compl_iff,not_not] using hmem
      have p := (shape _ (hv v hv')).mp vm
      rw [affine_shift C i x v t] at p
      have k : -⟪normal C i,v⟫_ℝ ≤ peakWidth C i V false := by
        unfold peakWidth
        simp only [Bool.false_eq_true,ite_false]
        have e := MultiLoss.le_maximum (V.image Neg.neg) (fun w => ⟪normal C i,w⟫_ℝ)
          (Finset.mem_image_of_mem Neg.neg hv')
        simpa only [MultiLoss.peak,inner_neg_right,direction] using e
      exact ⟨h,by linarith [mul_le_mul_of_nonneg_left k ht.le]⟩
    rintro ⟨h,p⟩
    have pos : 0 < peakWidth C i V false := by
      by_contra! hp
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hp]
    have e := MultiLoss.maximum_mem (V.image Neg.neg) (fun w => ⟪normal C i,w⟫_ℝ)
    change peakWidth C i V false = 0 ∨
      ∃ w ∈ V.image Neg.neg, ⟪normal C i,w⟫_ℝ = peakWidth C i V false at e
    obtain e|⟨w,hw,eq⟩ := e
    · linarith
    obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hw
    refine ⟨h,v,hv',?_⟩
    have vm : x+t • v ∈ U := (shape _ (hv v hv')).mpr ?_
    · exact fun h => h vm
    rw [inner_neg_right] at eq
    rw [affine_shift C i x v t]
    have eq' := congrArg (t*·) eq
    linarith
  · change x ∈ MultiLoss.exit U (V.image (fun v => t • v)) ↔
      G.g x ∈ Ico (-t*peakWidth C i V true) 0
    rw [mem_scaled (D:=U) V t x,shape x (mem_ball_self hr),mem_Ico]
    constructor
    · rintro ⟨h,v,hv',hmem⟩
      have p := le_of_not_gt ((shape _ (hv v hv')).not.mp hmem)
      rw [affine_shift C i x v t] at p
      have k : ⟪normal C i,v⟫_ℝ ≤ peakWidth C i V true :=
        MultiLoss.le_maximum V _ hv'
      exact ⟨by linarith [mul_le_mul_of_nonneg_left k ht.le],h⟩
    rintro ⟨p,h⟩
    have pos : 0 < peakWidth C i V true := by
      by_contra! hp
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hp]
    have e := MultiLoss.maximum_mem V (fun v => ⟪normal C i,v⟫_ℝ)
    change peakWidth C i V true = 0 ∨
      ∃ v ∈ V, ⟪normal C i,v⟫_ℝ = peakWidth C i V true at e
    obtain e|⟨v,hv',eq⟩ := e
    · linarith
    refine ⟨h,v,hv',?_⟩
    apply (shape _ (hv v hv')).not.mpr
    rw [affine_shift C i x v t,eq]
    linarith

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.local_exit_iff
