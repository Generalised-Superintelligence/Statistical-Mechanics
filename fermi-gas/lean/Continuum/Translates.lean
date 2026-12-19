module

public import Continuum.Dilation

/-!
# Volume of successive translates of a convex set

In a train of n+1 equally spaced translates each new copy contributes
exactly the one-step volume loss. Dividing by n gives monotonicity of
that loss under inclusion. The argument needs no choice of transverse
coordinates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Continuum.Dilation
namespace Continuum.Translates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S B : Set E} {v : E}

def chain (S : Set E) (v : E) (n : ℕ) := {x | ∃ k : ℕ, k ≤ n ∧ x + k • v ∈ S}

omit [NormedSpace ℝ E] in
theorem start (S : Set E) (v : E) : chain S v 0 = S := by
  ext x
  simp [chain]

omit [NormedSpace ℝ E] in
theorem split (S : Set E) (v : E) (n : ℕ) :
    chain S v (n+1) = S ∪ (fun x => x + v) ⁻¹' chain S v n := by
  ext x
  constructor
  · rintro ⟨_|k,p,h⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨k,Nat.le_of_succ_le_succ p,by simpa [succ_nsmul,add_assoc,add_comm,add_left_comm] using h⟩
  · rintro (m|⟨k,p,h⟩)
    · exact ⟨0,Nat.zero_le _,by simpa using m⟩
    · exact ⟨k+1,Nat.succ_le_succ p,by simpa [succ_nsmul,add_assoc,add_comm,add_left_comm] using h⟩

theorem no_return (cv : Convex ℝ S) {x : E} (hx : x ∈ leave S v) (n : ℕ) :
    x+v ∉ chain S v n := by
  rintro ⟨k,_,hit⟩
  have hn : (1:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by simp
  have h : x + (k+1) • v ∈ S := by simpa [succ_nsmul,add_assoc,add_comm,add_left_comm] using hit
  have a := cv.add_smul_mem hx.1 h
    (show ((↑(k+1:ℕ):ℝ)⁻¹) ∈ Icc (0:ℝ) 1 from ⟨by positivity,inv_le_one_of_one_le₀ hn⟩)
  apply hx.2
  change v+x ∈ S
  rw [add_comm]
  rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (↑(k+1:ℕ):ℝ) ≠ 0)] at a

omit [NormedSpace ℝ E] in
theorem append (S : Set E) (v : E) (n : ℕ) :
    chain S v (n+1) = leave S v ∪ (fun x => x + v) ⁻¹' chain S v n := by
  rw [split]
  ext x
  constructor
  · rintro (hx|h)
    · by_cases yes : v+x ∈ S
      · exact Or.inr ⟨0,Nat.zero_le _,by simpa [add_comm] using yes⟩
      · exact Or.inl ⟨hx,yes⟩
    · exact Or.inr h
  · rintro (⟨h,_⟩|h)
    · exact Or.inl h
    · exact Or.inr h

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
theorem measurable (m : MeasurableSet S) (v : E) (n : ℕ) : MeasurableSet (chain S v n) := by
  induction n with
  | zero => rwa [start]
  | succ n ih =>
    rw [split]
    exact m.union (ih.preimage (continuous_id.add continuous_const).measurable)

variable {μ : Measure E} [μ.IsAddRightInvariant]

omit [NormedSpace ℝ E] in
theorem finite (fin : μ S < ⊤) (v : E) (n : ℕ) : μ (chain S v n) < ⊤ := by
  induction n with
  | zero => rwa [start]
  | succ n ih =>
    rw [split]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [measure_preimage_add_right]
    exact ENNReal.add_lt_top.mpr ⟨fin,ih⟩

theorem volume_eq (cv : Convex ℝ S) (m : MeasurableSet S) (fin : μ S < ⊤) (v : E) (n : ℕ) :
    μ.real (chain S v n) = μ.real S + n * loss μ S v := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have sep : Disjoint (leave S v) ((fun x => x+v) ⁻¹' chain S v n) :=
      disjoint_left.mpr fun _ h => no_return cv h n
    have f : μ ((fun x => x+v) ⁻¹' chain S v n) ≠ ⊤ := by
      rw [measure_preimage_add_right]
      exact (finite fin v n).ne
    rw [append,measureReal_union sep
      ((measurable m v n).preimage (continuous_id.add continuous_const).measurable)
      (measure_ne_top_of_subset sdiff_subset fin.ne) f]
    have e : μ.real ((fun x => x+v) ⁻¹' chain S v n) = μ.real (chain S v n) := by
      rw [Measure.real,measure_preimage_add_right]; rfl
    rw [e,ih,Nat.cast_succ,loss]
    ring

theorem monotone (cv : Convex ℝ S) (m : MeasurableSet S) (cv' : Convex ℝ B)
    (m' : MeasurableSet B) (fin : μ B < ⊤) (sub : S ⊆ B) (v : E) :
    loss μ S v ≤ loss μ B v := by
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt ((μ.real B - μ.real S) / (loss μ S v - loss μ B v))
  have sub' : chain S v n ⊆ chain B v n := by
    rintro x ⟨k,hk,h⟩
    exact ⟨k,hk,sub h⟩
  have r := measureReal_mono sub' (finite fin v n).ne
  rw [volume_eq cv m ((measure_mono sub).trans_lt fin),volume_eq cv' m' fin] at r
  linarith only [r,(div_lt_iff₀ (sub_pos.mpr bad)).mp hn]

end Continuum.Translates
