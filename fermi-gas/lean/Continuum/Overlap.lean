module

public import Continuum.Translates

/-!
# Increments of the volume lost under translation

The next increment is the loss of the current overlap. Over a short
ray that overlap contains a single contracted copy of the whole body.
The same copy works at every step of any subdivision.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
open Continuum.Dilation
namespace Continuum.Overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {v c : E} {s t b : ℝ}

def stay (S : Set E) (z : E) := S ∩ (fun x => x+z) ⁻¹' S

theorem convex_stay (cv : Convex ℝ S) (v : E) : Convex ℝ (stay S v) :=
  cv.inter (cv.translate_preimage_left v)

omit [NormedSpace ℝ E] in
theorem open_stay (op : IsOpen S) (v : E) : IsOpen (stay S v) :=
  op.inter (op.preimage (continuous_id.add continuous_const))

theorem between (cv : Convex ℝ S) {x : E} (hx : x ∈ S) (hv : x + b • v ∈ S)
    (pb : 0 < b) (pt : 0 ≤ t) (le : t ≤ b) : x + t • v ∈ S := by
  have a := cv.add_smul_mem hx hv (show t/b ∈ Icc (0:ℝ) 1 from
    ⟨by positivity,(div_le_one pb).mpr le⟩)
  rwa [smul_smul,div_mul_cancel₀ _ pb.ne'] at a

theorem twice (cv : Convex ℝ S) (v : E) (ps : 0 ≤ s) (pt : 0 < t) :
    stay (stay S (s • v)) (t • v) = stay S ((s+t) • v) := by
  ext x
  simp only [stay,mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨⟨a,_⟩,_,c⟩
    exact ⟨a,by rwa [add_smul,add_comm (s • v),← add_assoc]⟩
  · rintro ⟨a,c⟩
    have pos := add_pos_of_nonneg_of_pos ps pt
    refine ⟨⟨a,between cv a c pos ps (by linarith)⟩,between cv a c pos pt.le (by linarith),?_⟩
    rwa [add_smul,add_comm (s • v),← add_assoc] at c

theorem inside (cv : Convex ℝ S) (hc : c ∈ S) (hv : c + b • v ∈ S)
    (ps : 0 < s) (lt : s < b) (pt : 0 ≤ t) (ts : t ≤ s) :
    body S c (1-s/b) ⊆ stay S (t • v) := by
  have pb : 0 < b := ps.trans lt
  have pu : 0 < s/b := by positivity
  have lu := (div_lt_one pb).mpr lt
  intro x hx
  have a : x ∈ S := by
    simpa using Dilation.inner cv pu lu hx (v := (0:E)) (by simpa using hc)
  have y : c + (s/b)⁻¹ • (s • v) ∈ S := by
    rw [smul_smul,inv_div,div_mul_cancel₀ _ ps.ne']
    exact hv
  exact ⟨a,between cv a (Dilation.inner cv pu lu hx y) ps pt ts⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [NormedSpace ℝ E] in
theorem difference (op : IsOpen S) (fin : μ S < ⊤) (z : E) :
    loss μ S z = μ.real S - μ.real (stay S z) := by
  have e : leave S z = S \ stay S z := by
    ext x
    simp only [leave,stay,mem_sdiff,mem_preimage,mem_inter_iff,add_comm z x]
    tauto
  rw [loss,e]
  exact measureReal_sdiff inter_subset_left (open_stay op z).measurableSet fin.ne

theorem increment (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (v : E) (ps : 0 ≤ s) (pt : 0 < t) :
    loss μ S ((s+t) • v) = loss μ S (s • v) + loss μ (stay S (s • v)) (t • v) := by
  have f : μ (stay S (s • v)) < ⊤ := (measure_mono inter_subset_left).trans_lt fin
  rw [difference op fin,difference op fin,difference (open_stay op _) f,twice cv v ps pt]
  ring

omit [BorelSpace E] in
theorem ray_mono (cv : Convex ℝ S) (fin : μ S < ⊤) (v : E) (pt : 0 < t)
    (ps : 0 ≤ s) (st : s ≤ t) : loss μ S (s • v) ≤ loss μ S (t • v) := by
  have sub := ray cv (t • v) (show s/t ∈ Icc (0:ℝ) 1 from
    ⟨by positivity,(div_le_one pt).mpr st⟩)
  rw [smul_smul,div_mul_cancel₀ _ pt.ne'] at sub
  exact measureReal_mono sub (measure_ne_top_of_subset sdiff_subset fin.ne)

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem volume_body (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set E) (c : E) (p : 0 ≤ t) :
    μ.real (body S c t) = t ^ Module.finrank ℝ E * μ.real S := by
  rw [body,Measure.real,measure_preimage_add_right,Measure.addHaar_smul_of_nonneg μ p,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem linear_bound (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c + b • v ∈ S) (pb : 0 < b) (pt : 0 < t) :
    loss μ S (t • v) ≤ ((Module.finrank ℝ E:ℝ) + 1) * μ.real S * (t/b) := by
  let n := Module.finrank ℝ E
  have pos : 0 ≤ μ.real S := measureReal_nonneg
  by_cases lt : t < b
  · have incl := inside cv hc hv pt lt pt.le le_rfl
    have sub := measureReal_mono incl (measure_ne_top_of_subset inter_subset_left fin.ne)
    have q := (div_lt_one pb).mpr lt
    rw [volume_body μ S c (sub_nonneg.mpr q.le)] at sub
    have be := one_add_mul_le_pow (show -2 ≤ -(t/b) by linarith) n
    rw [← sub_eq_add_neg] at be
    have e := (mul_le_mul_of_nonneg_right be pos).trans sub
    rw [difference op fin]
    change _ ≤ ((n:ℝ)+1) * _ * _
    linarith only [e,show 0 ≤ μ.real S * (t/b) by positivity]
  · have le := (one_le_div pb).mpr (le_of_not_gt lt)
    exact (measureReal_mono sdiff_subset fin.ne).trans
      ((le_mul_of_one_le_left pos (by simp : 1 ≤ (n:ℝ) + 1)).trans
        (le_mul_of_one_le_right (by positivity) le))

end Continuum.Overlap
