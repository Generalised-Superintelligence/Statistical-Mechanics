module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

/-!
# Changing the scale of a convex cut

An affine dilation of the sample scales volume and rescales the
displacement inversely. Convexity makes the exit set monotone along
each ray. These two facts apply before any boundary regularity is
assumed.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Continuum.Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {c x v : E} {a u : ℝ}

/-- Dilation of ratio a about the center c. -/
def body (S : Set E) (c : E) (a : ℝ) := (fun x => x + (a-1) • c) ⁻¹' (a • S)

def leave (S : Set E) (v : E) := S \ (fun x => v+x) ⁻¹' S

theorem shifted (S : Set E) (c : E) (a : ℝ) :
    body S c a = (-((a-1) • c)) +ᵥ (a • S) := by
  ext y
  change y + (a-1) • c ∈ a • S ↔ ∃ z ∈ a • S, -((a-1) • c) + z = y
  exact ⟨fun m => ⟨_,m,by abel⟩,by rintro ⟨z,hz,rfl⟩; simpa [add_comm,add_assoc] using hz⟩

theorem convex (hs : Convex ℝ S) (c : E) (a : ℝ) : Convex ℝ (body S c a) := by
  rw [shifted]
  exact (hs.smul a).vadd _

theorem opened (hs : IsOpen S) (c : E) (p : 0 < a) : IsOpen (body S c a) :=
  (hs.smul₀ p.ne').preimage (continuous_id.add continuous_const)

theorem bounded (hs : Bornology.IsBounded S) (c : E) (a : ℝ) :
    Bornology.IsBounded (body S c a) := by
  rw [shifted]
  exact (hs.smul₀ a).vadd _

theorem leave_scale (ha : 0 < a) (S : Set E) (v : E) :
    leave (a • S) v = a • leave S (a⁻¹ • v) := by
  ext y
  simp only [leave,mem_sdiff,mem_preimage,mem_smul_set_iff_inv_smul_mem₀ ha.ne',smul_add]

theorem leave_body (S : Set E) (c : E) (a : ℝ) (v : E) :
    leave (body S c a) v = (fun x => x + (a-1) • c) ⁻¹' leave (a • S) v := by
  ext y
  simp only [leave,body,mem_sdiff,mem_preimage,add_assoc]

theorem ray (hs : Convex ℝ S) (v : E) (hu : u ∈ Icc (0:ℝ) 1) :
    leave S (u • v) ⊆ leave S v := by
  rintro y ⟨hy,ne⟩
  refine ⟨hy,fun hv => ne ?_⟩
  change u • v + y ∈ S
  change v + y ∈ S at hv
  rw [add_comm] at hv ⊢
  exact hs.add_smul_mem hy hv hu

/-- A displacement of length at most one fits into the outer dilation
if S contains the closed ball of radius 1/u about c. -/
theorem outer (hs : Convex ℝ S) (p : 0 < u) (hx : x ∈ S)
    (hy : c + u⁻¹ • v ∈ S) : x+v ∈ body S c (1+u) := by
  let r := 1 + u
  have pos : 0 < r := by unfold r; positivity
  have q := hs hx hy (show 0 ≤ r⁻¹ by positivity) (show 0 ≤ u/r by positivity)
    (by unfold r; field_simp)
  change x + v + (1+u-1) • c ∈ r • S
  refine mem_smul_set.mpr ⟨_,q,?_⟩
  rw [smul_add,smul_inv_smul₀ pos.ne',smul_smul,mul_div_cancel₀ _ pos.ne',smul_add,
    smul_inv_smul₀ p.ne',add_sub_cancel_left]
  abel

theorem inner (hs : Convex ℝ S) (p : 0 < u) (lt : u < 1)
    (hx : x ∈ body S c (1-u)) (hy : c + u⁻¹ • v ∈ S) : x+v ∈ S := by
  obtain ⟨z,hz,eq⟩ := mem_smul_set.mp (show x + (1-u-1) • c ∈ (1-u) • S from hx)
  have q := hs hz hy (sub_nonneg.mpr lt.le) p.le (sub_add_cancel _ _)
  rw [eq,smul_add,smul_inv_smul₀ p.ne',show 1-u-1 = -u by ring,neg_smul] at q
  convert q using 1
  abel

section Volume

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def loss (μ : Measure E) (S : Set E) (v : E) := μ.real (leave S v)

theorem scaling (ha : 0 < a) (S : Set E) (v : E) :
    loss μ (a • S) v = a ^ Module.finrank ℝ E * loss μ S (a⁻¹ • v) := by
  rw [loss,leave_scale ha,Measure.real,Measure.addHaar_smul_of_nonneg μ ha.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem centered (ha : 0 < a) (S : Set E) (c v : E) :
    loss μ (body S c a) v = a ^ Module.finrank ℝ E * loss μ S (a⁻¹ • v) := by
  rw [← scaling μ ha,loss,leave_body,Measure.real,measure_preimage_add_right]
  rfl

theorem upper (ha : 1 ≤ a) (hs : Convex ℝ S) (fin : μ S < ⊤) (c v : E) :
    loss μ (body S c a) v ≤ a ^ Module.finrank ℝ E * loss μ S v := by
  have p : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [centered μ p]
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (ray hs v ⟨by positivity,inv_le_one_of_one_le₀ ha⟩)
    (measure_ne_top_of_subset sdiff_subset fin.ne)) (by positivity)

theorem lower (ha : 0 < a) (le : a ≤ 1) (hs : Convex ℝ S) (fin : μ S < ⊤) (c v : E) :
    a ^ Module.finrank ℝ E * loss μ S v ≤ loss μ (body S c a) v := by
  have incl := ray hs (a⁻¹ • v) ⟨ha.le,le⟩
  rw [smul_inv_smul₀ ha.ne'] at incl
  rw [centered μ ha]
  exact mul_le_mul_of_nonneg_left (measureReal_mono incl
    (measure_ne_top_of_subset sdiff_subset fin.ne)) (by positivity)

end Volume
end Continuum.Dilation
