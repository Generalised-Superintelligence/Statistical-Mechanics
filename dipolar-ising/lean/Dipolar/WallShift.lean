module

public import Dipolar.LineRigidity
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Tactic

/-!
# The first return to a wall

An injective stationary shift induces a measure-preserving map on a
measurable wall event. The proof partitions the event by first return time.
Poincaré recurrence supplies the source partition up to null sets.
-/

@[expose] public section
noncomputable section

open Set Function Filter MeasureTheory

namespace Dipolar.WallShift

variable {Ω : Type*}

/-- The part of the wall event with first return time n+1. -/
def returnPiece (shift : Ω → Ω) (wall : Set Ω) (n : ℕ) : Set Ω :=
  {x | x ∈ wall ∧ (shift^[n + 1]) x ∈ wall ∧
    ∀ k < n, (shift^[k + 1]) x ∉ wall}

/-- The first positive return time, set to zero off the recurrent part
of the wall event. -/
def returnTime (shift : Ω → Ω) (wall : Set Ω) (x : Ω) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ returnPiece shift wall n then Nat.find h + 1 else 0

/-- The next wall, with the identity used off the recurrent part of the event. -/
def nextWall (shift : Ω → Ω) (wall : Set Ω) (x : Ω) : Ω :=
  (shift^[returnTime shift wall x]) x

private theorem distinct_piece {shift : Ω → Ω} {wall : Set Ω} {x : Ω} {m n : ℕ}
    (hm : x ∈ returnPiece shift wall m) (hn : x ∈ returnPiece shift wall n) : m = n := by
  rcases lt_trichotomy m n with lt | same | gt
  · exact (hn.2.2 m lt hm.2.1).elim
  · exact same
  · exact (hm.2.2 n gt hn.2.1).elim

/-- A point in the nth return piece has return time n+1. -/
theorem returnTime_on_piece {shift : Ω → Ω} {wall : Set Ω} {n : ℕ} {x : Ω}
    (piece : x ∈ returnPiece shift wall n) :
    returnTime shift wall x = n + 1 := by
  classical
  have h : ∃ k, x ∈ returnPiece shift wall k := ⟨n, piece⟩
  unfold returnTime
  rw [dite_eq_left h, distinct_piece (Nat.find_spec h) piece]

/-- On a return piece the induced map is precisely the corresponding
positive iterate. -/
theorem nextWall_on_piece {shift : Ω → Ω} {wall : Set Ω} {n : ℕ} {x : Ω}
    (piece : x ∈ returnPiece shift wall n) :
    nextWall shift wall x = (shift^[n + 1]) x := by
  rw [nextWall, returnTime_on_piece piece]

variable [MeasurableSpace Ω]

private theorem measurable_piece {shift : Ω → Ω} {wall : Set Ω}
    (shift_meas : Measurable shift) (wall_meas : MeasurableSet wall) (n : ℕ) :
    MeasurableSet (returnPiece shift wall n) := by
  have form : returnPiece shift wall n =
      wall ∩ ((shift^[n + 1]) ⁻¹' wall) ∩ (⋃ k : Fin n, (shift^[k.val + 1]) ⁻¹' wall)ᶜ := by
    ext x
    simp only [returnPiece, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_iUnion, not_exists, Fin.forall_iff]
    tauto
  rw [form]
  exact (wall_meas.inter (shift_meas.iterate _ wall_meas)).inter
    ((MeasurableSet.iUnion fun k : Fin n => shift_meas.iterate (k.val + 1) wall_meas).compl)

/-- The return duration is measurable even before imposing stationarity
or recurrence of the shift. -/
theorem measurable_returnTime {shift : Ω → Ω} {wall : Set Ω}
    (shift_meas : Measurable shift) (wall_meas : MeasurableSet wall) :
    Measurable (returnTime shift wall) := by
  intro S hS
  have form : returnTime shift wall ⁻¹' S =
      (⋃ n : {n : ℕ // n + 1 ∈ S}, returnPiece shift wall n.val) ∪
      ((⋃ n, returnPiece shift wall n)ᶜ ∩ (fun _ : Ω => (0 : ℕ)) ⁻¹' S) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases h : ∃ n, x ∈ returnPiece shift wall n
    · obtain ⟨n, hn⟩ := h
      rw [returnTime_on_piece hn]
      constructor
      · intro hx
        exact Or.inl ⟨⟨n, hx⟩, hn⟩
      · rintro (⟨⟨m, hm⟩, hm_piece⟩ | ⟨missing, _⟩)
        · have same : m = n := distinct_piece hm_piece hn
          exact same ▸ hm
        · exact (missing ⟨n, hn⟩).elim
    · unfold returnTime
      rw [dite_eq_right h]
      constructor
      · intro hx
        exact Or.inr ⟨h, hx⟩
      · rintro (⟨n, hn⟩ | ⟨_, hx⟩)
        · exact (h ⟨n, hn⟩).elim
        · exact hx
  rw [form]
  exact (MeasurableSet.iUnion fun n : {n : ℕ // n + 1 ∈ S} =>
    measurable_piece shift_meas wall_meas n.val).union
    ((MeasurableSet.iUnion fun n => measurable_piece shift_meas wall_meas n).compl.inter
      (measurable_const hS))

private theorem measurable_nextWall {shift : Ω → Ω} {wall : Set Ω}
    (shift_meas : Measurable shift) (wall_meas : MeasurableSet wall) :
    Measurable (nextWall shift wall) := by
  intro S hs
  have form : nextWall shift wall ⁻¹' S =
      (⋃ n, returnPiece shift wall n ∩ ((shift^[n + 1]) ⁻¹' S)) ∪
      ((⋃ n, returnPiece shift wall n)ᶜ ∩ S) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases h : ∃ n, x ∈ returnPiece shift wall n
    · obtain ⟨n, hn⟩ := h
      rw [nextWall_on_piece hn]
      constructor
      · intro hx
        exact Or.inl ⟨n, hn, hx⟩
      · rintro (⟨m, hm, hx⟩ | ⟨missing, _⟩)
        · rwa [distinct_piece hm hn] at hx
        · exact (missing ⟨n, hn⟩).elim
    · unfold nextWall returnTime
      rw [dite_eq_right h, Function.iterate_zero_apply]
      constructor
      · intro hx
        exact Or.inr ⟨h, hx⟩
      · rintro (⟨n, hn, _⟩ | ⟨_, hx⟩)
        · exact (h ⟨n, hn⟩).elim
        · exact hx
  rw [form]
  exact (MeasurableSet.iUnion fun n => (measurable_piece shift_meas wall_meas n).inter
    (shift_meas.iterate _ hs)).union
    ((MeasurableSet.iUnion fun n => measurable_piece shift_meas wall_meas n).compl.inter hs)

private theorem iterate_embedding {shift : Ω → Ω} (emb : MeasurableEmbedding shift) :
    ∀ n, MeasurableEmbedding (shift^[n])
  | 0 => MeasurableEmbedding.id
  | n + 1 => (iterate_embedding emb n).comp emb

omit [MeasurableSpace Ω] in
private theorem return_images_disjoint {shift : Ω → Ω} {wall : Set Ω}
    (injective : Function.Injective shift) :
    Pairwise (Disjoint on fun n => (shift^[n + 1]) '' returnPiece shift wall n) := by
  have ordered (m n : ℕ) (lt : m < n) :
      Disjoint ((shift^[m + 1]) '' returnPiece shift wall m)
        ((shift^[n + 1]) '' returnPiece shift wall n) := by
    apply Set.disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, same⟩
    have previous : (shift^[n - m]) y = x := by
      apply injective.iterate (m + 1)
      rw [← Function.iterate_add_apply, show m + 1 + (n - m) = n + 1 by omega]
      exact same
    have nret : (shift^[((n - m - 1) + 1)]) y ∉ wall :=
      hy.2.2 (n - m - 1) (by omega)
    rw [show (n - m - 1) + 1 = n - m by omega, previous] at nret
    exact nret hx.1
  intro i j neq
  rcases lt_or_gt_of_ne neq with lt | gt
  · exact ordered i j lt
  · exact (ordered j i gt).symm

private theorem return_pieces_cover_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {shift : Ω → Ω} {wall : Set Ω} (pres : MeasurePreserving shift μ μ)
    (wall_meas : MeasurableSet wall) :
    (⋃ n, returnPiece shift wall n) =ᵐ[μ] wall := by
  classical
  filter_upwards [pres.conservative.ae_mem_imp_frequently_image_mem wall_meas.nullMeasurableSet]
    with x frequent
  constructor
  · intro hx
    obtain ⟨_, h⟩ := mem_iUnion.1 hx
    exact h.1
  · intro hx
    obtain ⟨k, positive, visit⟩ := (frequently_atTop.1 (frequent hx)) 1
    have exists_return : ∃ n : ℕ, (shift^[n + 1]) x ∈ wall :=
      ⟨k - 1, by rw [show k - 1 + 1 = k by omega]; exact visit⟩
    exact mem_iUnion.2 ⟨Nat.find exists_return, hx, Nat.find_spec exists_return,
      fun _ lt => Nat.find_min exists_return lt⟩

/-- Almost every point of the wall event has positive return duration. -/
theorem returnTime_pos_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {shift : Ω → Ω} {wall : Set Ω} (pres : MeasurePreserving shift μ μ)
    (wall_meas : MeasurableSet wall) :
    ∀ᵐ x ∂μ.restrict wall, 0 < returnTime shift wall x := by
  filter_upwards [ae_restrict_mem wall_meas, ae_restrict_of_ae (return_pieces_cover_ae pres wall_meas)]
    with x mem_wall cover
  obtain ⟨n, hn⟩ := mem_iUnion.1 (cover.mpr mem_wall)
  rw [returnTime_on_piece hn]
  omega

/-- The first-return map preserves the restriction of any finite invariant
measure to the wall event. A measurable embedding suffices for the shift.
The wall measure may be zero. -/
theorem nextWall_measurePreserving {μ : Measure Ω} [IsFiniteMeasure μ]
    {shift : Ω → Ω} {wall : Set Ω} (pres : MeasurePreserving shift μ μ)
    (emb : MeasurableEmbedding shift) (wall_meas : MeasurableSet wall) :
    MeasurePreserving (nextWall shift wall) (μ.restrict wall) (μ.restrict wall) := by
  classical
  let A := returnPiece shift wall
  let B := fun n => (shift^[n + 1]) '' A n
  have hA (n : ℕ) : MeasurableSet (A n) := measurable_piece pres.measurable wall_meas n
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (iterate_embedding emb (n + 1)).measurableSet_image.2 (hA n)
  have apartA : Pairwise (Disjoint on A) := fun _ _ unequal =>
    Set.disjoint_left.2 fun _ hm hn => unequal (distinct_piece hm hn)
  have apartB : Pairwise (Disjoint on B) := return_images_disjoint emb.injective
  have source : (⋃ n, A n) =ᵐ[μ] wall := return_pieces_cover_ae pres wall_meas
  have target_in : (⋃ n, B n) ⊆ wall := by
    intro y hy
    obtain ⟨_, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact hx.2.1
  have branch (n : ℕ) : Measure.map (nextWall shift wall) (μ.restrict (A n)) = μ.restrict (B n) := by
    have agrees : nextWall shift wall =ᵐ[μ.restrict (A n)] shift^[n + 1] := by
      filter_upwards [ae_restrict_mem (hA n)] with _ hx using nextWall_on_piece hx
    rw [Measure.map_congr agrees]
    exact ((pres.iterate (n + 1)).restrict_image_emb (iterate_embedding emb _) (A n)).map_eq
  have f_meas := measurable_nextWall pres.measurable wall_meas
  have mapped : Measure.map (nextWall shift wall) (μ.restrict wall) = μ.restrict (⋃ n, B n) := by
    rw [← Measure.restrict_congr_set source, Measure.restrict_iUnion apartA hA,
      Measure.map_sum f_meas.aemeasurable, Measure.restrict_iUnion apartB hB]
    exact congrArg Measure.sum (funext branch)
  have mass : μ (⋃ n, B n) = μ wall := by
    have values := congrArg (fun m : Measure Ω => m univ) mapped
    simpa only [Measure.map_apply f_meas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] using values.symm
  have leftover : μ (wall \ ⋃ n, B n) = 0 := by
    rw [measure_sdiff target_in (MeasurableSet.iUnion hB).nullMeasurableSet (measure_ne_top μ _),
      mass, tsub_self]
  have target : (⋃ n, B n) =ᵐ[μ] wall :=
    target_in.eventuallySubset.antisymm (ae_subset.2 leftover)
  exact ⟨f_meas, mapped.trans (Measure.restrict_congr_set target)⟩

/-- Apply the exponential run comparison to the return durations of a
measurable wall event in an original stationary system. -/
theorem wall_exponential_comparison {μ : Measure Ω} [IsFiniteMeasure μ]
    {shift : Ω → Ω} {wall : Set Ω} (pres : MeasurePreserving shift μ μ)
    (emb : MeasurableEmbedding shift) (wall_meas : MeasurableSet wall)
    {ξ : ℝ} (ξ_pos : 0 < ξ) (ξ_lt_one : ξ < 1) :
    let ν := μ.restrict wall
    let length := returnTime shift wall
    let τ := nextWall shift wall
    ∃ z : Ω → ℝ, Measurable z ∧ (∀ x, 0 ≤ z x ∧ z x ≤ 1) ∧
      (∀ᵐ x ∂ν, z x = 1 - ξ ^ length x * z (τ x)) ∧
      (let loss := ∫ x, (1 / (1 + ξ ^ length x) - z x) ∂ν
      0 ≤ loss ∧ (loss = 0 ↔ ∀ᵐ x ∂ν, ∀ n : ℕ, length ((τ^[n]) x) = length x)) :=
  Dipolar.LineRigidity.exponential_run_comparison_exists
    (nextWall_measurePreserving pres emb wall_meas) (returnTime shift wall) ξ_pos ξ_lt_one
    (measurable_returnTime pres.measurable wall_meas) (returnTime_pos_ae pres wall_meas)

end Dipolar.WallShift

#print axioms Dipolar.WallShift.nextWall_on_piece
#print axioms Dipolar.WallShift.measurable_returnTime
#print axioms Dipolar.WallShift.returnTime_pos_ae
#print axioms Dipolar.WallShift.nextWall_measurePreserving
#print axioms Dipolar.WallShift.wall_exponential_comparison
