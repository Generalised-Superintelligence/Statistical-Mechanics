module

public import Continuum.UniversalExcess

/-!
# Opposite cuts perpendicular to a box axis
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin)
open Continuum.Band (Window move)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.WindowVariation (Variation)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthOperator (Valid applyAll slope delta)
open Continuum.WidthChange (Curvature second)
namespace Continuum.AxisSection

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X Y Z Γ W : Window E} {n : ℕ} {α η K R M r s t a L : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w : ι → ℝ} {i : ι} {u : Sphere E}

def axis (i : ι) : Sphere E := ⟨b i,by simp⟩

def upper (u : Sphere E) (t : ℝ) := {x : E | t ≤ ⟪(u:E),x⟫_ℝ}

omit [FiniteDimensional ℝ E] in
theorem measured (u : Sphere E) (t : ℝ) : MeasurableSet (upper u t) :=
  measurableSet_le measurable_const (by fun_prop)

def cap (X : Window E) (u : Sphere E) (t : ℝ) :=
  WindowSlice.cut X (measured u t)

theorem closed (p : 0 < α) (Γ X : Window E) (u : Sphere E) (t : ℝ) :
    value α (mask X (flip u) t) Γ = value α (cap X u t) Γ := by
  obtain ⟨R,_,e⟩ := GrowingMask.radius X
  have b : X.region ⊆ closedBall (0:E) R := fun y i =>
    mem_closedBall.mpr (by simpa using e y i)
  symm
  apply TraceModulus.agrees p
  refine le_antisymm ?_ measureReal_nonneg
  have g := PlaneMask.difference b (measured u t) (flip u) t (c:=0) le_rfl
  rw [mul_zero] at g
  apply g
  intro x _ i
  change 0 < |⟪-(u:E),x⟫_ℝ+t| at i
  change t ≤ ⟪(u:E),x⟫_ℝ ↔ ⟪-(u:E),x⟫_ℝ+t < 0
  rw [inner_neg_left] at i ⊢
  rcases lt_abs.mp i with k|k <;> constructor <;> intro <;> linarith

omit [FiniteDimensional ℝ E] in
theorem lower (w : ι → ℝ) (i : ι) (g : t ≤ a) :
    mask (box b (update w i a)) (axis b i) (-t) = box b (update w i t) := by
  apply Rectangles.ext
  intro x
  rw [← AxisSlab.origin b w i a,← AxisSlab.origin b w i t]
  change x ∈ (slab b w i 0 a).region ∧ ⟪b i,x⟫_ℝ + -t < 0 ↔ _
  rw [AxisSlab.member,AxisSlab.member,mem_Ico,mem_Ico]
  exact ⟨fun h => ⟨⟨h.1.1.1,by linarith [h.2]⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.trans_le g⟩,h.2⟩,by linarith [h.1.2]⟩⟩

omit [FiniteDimensional ℝ E] in
theorem higher (w : ι → ℝ) (i : ι) (a : ℝ) (g : 0 ≤ t) :
    cap (box b (update w i a)) (axis b i) t = slab b w i t a := by
  apply Rectangles.ext
  intro x
  rw [← AxisSlab.origin b w i a]
  change x ∈ (slab b w i 0 a).region ∧ t ≤ ⟪b i,x⟫_ℝ ↔ _
  rw [AxisSlab.member,AxisSlab.member,mem_Ico,mem_Ico]
  exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨g.trans h.1.1,h.1.2⟩,h.2⟩,h.1.1⟩⟩

def sectionValue (α : ℝ) (Γ : Window E) (w : ι → ℝ) (i : ι) (a : ℝ) :=
  value α (box b (update w i a)) Γ

def split (α : ℝ) (Γ : Window E) (w : ι → ℝ) (i : ι) (a t : ℝ) :=
  pair α Γ (box b (update w i a)) (axis b i) (-t)

theorem formula (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι)
    (l : 0 ≤ t) (g : t ≤ a) :
    split b α Γ w i a t = sectionValue b α Γ w i t +
      sectionValue b α Γ w i (a-t) - sectionValue b α Γ w i a := by
  rw [split,pair,neg_neg,closed p,lower b w i g,higher b w i a l,slab,TraceExcess.move p]
  rfl

theorem support (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι) (a : ℝ)
    (k : t ∉ Ico 0 a) : split b α Γ w i a t = 0 := by
  let Q := box b (update w i a)
  let u := axis b i
  have j (x : E) (h : x ∈ Q.region) : ⟪(u:E),x⟫_ℝ ∈ Ico 0 a := by
    simpa only [update_self,u,axis] using
      (show ⟪b i,x⟫_ℝ ∈ Ico 0 (update w i a i) from h i)
  change pair α Γ Q u (-t) = 0
  rw [pair,neg_neg,closed p]
  by_cases l : 0 ≤ t
  · have y := le_of_not_gt fun e => k ⟨l,e⟩
    have z : mask Q u (-t) = Q := by
      apply Rectangles.ext
      intro x
      refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
      change ⟪(u:E),x⟫_ℝ + -t < 0
      linarith [(j _ h).2]
    have m : (cap Q u t).region = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x h => ((j x h.1).2.trans_le y).not_ge h.2)
    rw [z,TraceExcess.void p m,add_zero,sub_self]
  have y := lt_of_not_ge l
  have z : cap Q u t = Q :=
    Rectangles.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,y.le.trans (j _ h).1⟩⟩
  have m : (mask Q u (-t)).region = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    have f : ⟪(u:E),x⟫_ℝ + -t < 0 := h.2
    linarith [(j x h.1).1]
  rw [z,TraceExcess.void p m,zero_add,sub_self]

theorem integral (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι) (a : ℝ) :
    total α Γ (box b (update w i a)) (axis b i) =
      ∫ t in Ico 0 a, split b α Γ w i a t := by
  rw [total,← integral_neg_eq_self, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  exact fun _ k => support b p Γ w i a k

theorem integrable (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι) (a : ℝ) :
    Integrable (split b α Γ w i a) :=
  (TwoFaces.integrable p Γ _ _).comp_neg

theorem shift (f : ℝ → ℝ) :
    (∫ t in Ico (1:ℝ) 2, f t) = ∫ t in Ico (0:ℝ) 1, f (t+1) := by
  rw [← integral_indicator measurableSet_Ico,← integral_add_right_eq_self _ (1:ℝ),
    ← integral_indicator measurableSet_Ico]
  congr 1
  ext t
  have h : t+1 ∈ Ico (1:ℝ) 2 ↔ t ∈ Ico (0:ℝ) 1 := by
    simp only [mem_Ico]
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  simp [indicator,h]

theorem interval (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι) :
    total α Γ (box b (update w i 2)) (axis b i) =
      (∫ t in Ico (0:ℝ) 1, split b α Γ w i 2 t) +
      ∫ t in Ico (0:ℝ) 1, split b α Γ w i 2 (t+1) := by
  have j := integrable b p Γ w i 2
  have l : Disjoint (Ico (0:ℝ) 1) (Ico 1 2) :=
    Set.disjoint_left.mpr fun _ u v => u.2.not_ge v.1
  rw [integral b p,← Ico_union_Ico_eq_Ico (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)≤2),
    setIntegral_union l measurableSet_Ico j.integrableOn j.integrableOn,shift]

end Continuum.AxisSection
