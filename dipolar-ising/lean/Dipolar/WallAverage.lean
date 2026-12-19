module

public import Dipolar.WallShift
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Wall-to-site averaging

Each wall with return time n+1 represents n+1 sites, from that wall
through the site immediately before the next wall. The finite-return
towers are disjoint and the invariant measure assigns each level the
same mass as its base. The resulting identity is stated for all
nonnegative functions of the run length.
-/

@[expose] public section
noncomputable section

open Set Function Filter MeasureTheory Finset
open scoped ENNReal

namespace Dipolar.WallAverage

open Dipolar.WallShift

variable {Ω : Type*}

/-- Sites at the n+1 possible depths in a run of length n+1. -/
def runSites (shift : Ω → Ω) (wall : Set Ω) (n : ℕ) : Set Ω :=
  ⋃ j : Fin (n + 1), (shift^[j.val]) '' returnPiece shift wall n

/-- Length of the run containing the site, with zero off the union of
the finite-return towers. -/
def siteLength (shift : Ω → Ω) (wall : Set Ω) (x : Ω) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ runSites shift wall n then Nat.find h + 1 else 0

private theorem depth_unique {shift : Ω → Ω} {wall : Set Ω}
    (injective : Injective shift) {m n j k : ℕ} {x y : Ω}
    (hx : x ∈ returnPiece shift wall m) (hy : y ∈ returnPiece shift wall n)
    (j_le : j ≤ m) (k_le : k ≤ n)
    (same : (shift^[j]) x = (shift^[k]) y) : j = k := by
  have no_early {m n j k : ℕ} {x y : Ω}
      (hx : x ∈ returnPiece shift wall m) (hy : y ∈ returnPiece shift wall n)
      (k_le : k ≤ n) (lt : j < k) (same : (shift^[j]) x = (shift^[k]) y) : False := by
    have predecessor : (shift^[k - j]) y = x := by
      apply injective.iterate j
      rw [← iterate_add_apply, show j + (k - j) = k by omega]
      exact same.symm
    have no_return := hy.2.2 (k - j - 1) (by omega)
    rw [show k - j - 1 + 1 = k - j by omega, predecessor] at no_return
    exact no_return hx.1
  rcases lt_trichotomy j k with lt | eq | gt
  · exact (no_early hx hy k_le lt same).elim
  · exact eq
  · exact (no_early hy hx j_le gt same.symm).elim

private theorem runSites_unique {shift : Ω → Ω} {wall : Set Ω}
    (injective : Injective shift) {m n : ℕ} {x : Ω}
    (hm : x ∈ runSites shift wall m) (hn : x ∈ runSites shift wall n) : m = n := by
  obtain ⟨j, y, hy, yx⟩ := mem_iUnion.1 hm
  obtain ⟨k, z, hz, zx⟩ := mem_iUnion.1 hn
  have depths := depth_unique injective hy hz (Nat.le_of_lt_succ j.isLt)
    (Nat.le_of_lt_succ k.isLt) (yx.trans zx.symm)
  have same : y = z := (injective.iterate j.val) (by simpa only [← depths] using yx.trans zx.symm)
  have times := (returnTime_on_piece hy).symm.trans ((congrArg (returnTime shift wall) same).trans
    (returnTime_on_piece hz))
  omega

/-- On all levels of the nth tower the length of the containing run is n+1. -/
theorem siteLength_on_runSites {shift : Ω → Ω} {wall : Set Ω}
    (injective : Injective shift) {n : ℕ} {x : Ω} (on_sites : x ∈ runSites shift wall n) :
    siteLength shift wall x = n + 1 := by
  classical
  have exists_run : ∃ m, x ∈ runSites shift wall m := ⟨n, on_sites⟩
  unfold siteLength
  rw [dite_eq_left exists_run, runSites_unique injective (Nat.find_spec exists_run) on_sites]

section Measure

variable [MeasurableSpace Ω] {μ : Measure Ω} {shift : Ω → Ω} {wall : Set Ω}

private theorem measurable_returnPiece (shift_meas : Measurable shift) (wall_meas : MeasurableSet wall)
    (n : ℕ) : MeasurableSet (returnPiece shift wall n) := by
  classical
  have form : returnPiece shift wall n = returnTime shift wall ⁻¹' ({n + 1} : Set ℕ) := by
    ext x
    simp only [Set.mem_preimage, mem_singleton_iff]
    constructor
    · exact returnTime_on_piece
    · intro same
      unfold returnTime at same
      split at same
      · rename_i exists_piece
        have eq : Nat.find exists_piece = n := by omega
        exact eq ▸ Nat.find_spec exists_piece
      · omega
  rw [form]
  exact measurable_returnTime shift_meas wall_meas (measurableSet_singleton _)

private theorem embedding_iter (emb : MeasurableEmbedding shift) :
    ∀ j, MeasurableEmbedding (shift^[j])
  | 0 => MeasurableEmbedding.id
  | j + 1 => (embedding_iter emb j).comp emb

private theorem measure_image_iter (pres : MeasurePreserving shift μ μ)
    (emb : MeasurableEmbedding shift) (j : ℕ) (A : Set Ω) :
    μ ((shift^[j]) '' A) = μ A := by
  have h := (pres.iterate j).measure_preimage_emb (embedding_iter emb j) ((shift^[j]) '' A)
  rw [preimage_image_eq _ (emb.injective.iterate j)] at h
  exact h.symm

private theorem measurable_runSites (emb : MeasurableEmbedding shift)
    (wall_meas : MeasurableSet wall) (n : ℕ) : MeasurableSet (runSites shift wall n) :=
  MeasurableSet.iUnion fun j : Fin (n + 1) => (embedding_iter emb j.val).measurableSet_image.2
    (measurable_returnPiece emb.measurable wall_meas n)

theorem measurable_siteLength (emb : MeasurableEmbedding shift)
    (wall_meas : MeasurableSet wall) : Measurable (siteLength shift wall) := by
  classical
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have e : siteLength shift wall ⁻¹' {0} = (⋃ i, runSites shift wall i)ᶜ := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,mem_compl_iff,mem_iUnion,siteLength]
      split <;> simp_all
    rw [e]
    exact (MeasurableSet.iUnion (measurable_runSites emb wall_meas)).compl
  | succ i =>
    have e : siteLength shift wall ⁻¹' {i+1} = runSites shift wall i := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff]
      refine ⟨?_,siteLength_on_runSites emb.injective⟩
      intro hx
      unfold siteLength at hx
      split at hx
      · rename_i h
        rw [← Nat.succ.inj hx]
        exact Nat.find_spec h
      · omega
    rw [e]
    exact measurable_runSites emb wall_meas i

/-- The measure of sites with finite run length n+1 is n+1 times the
measure of starting walls with that return duration. -/
theorem measure_runSites (pres : MeasurePreserving shift μ μ) (emb : MeasurableEmbedding shift)
    (wall_meas : MeasurableSet wall) (n : ℕ) :
    μ (runSites shift wall n) = ((n + 1 : ℕ) : ℝ≥0∞) * μ (returnPiece shift wall n) := by
  have separate : Pairwise (Disjoint on fun j : Fin (n + 1) => (shift^[j.val]) '' returnPiece shift wall n) := by
    intro j k different
    apply Set.disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, same⟩
    exact different (Fin.ext (depth_unique emb.injective hx hy (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ k.isLt) same.symm))
  unfold runSites
  rw [measure_iUnion separate fun j => (embedding_iter emb j.val).measurableSet_image.2
    (measurable_returnPiece pres.measurable wall_meas n)]
  simp_rw [measure_image_iter pres emb]
  rw [tsum_fintype, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

/-- For an invertible shift, a site with a wall at or before it belongs
almost surely to one of the finite-return towers. The tower's base is
the nearest such wall. -/
theorem finiteRunSites_ae_pastWall [IsFiniteMeasure μ]
    (shift : Ω ≃ᵐ Ω) (pres : MeasurePreserving shift μ μ) (wall_meas : MeasurableSet wall) :
    (⋃ n, runSites shift wall n) =ᵐ[μ] ⋃ j : ℕ, ((⇑shift.symm)^[j]) ⁻¹' wall := by
  classical
  have to_previous : LeftInverse (⇑shift.symm) (⇑shift) := shift.symm_apply_apply
  have to_current : LeftInverse (⇑shift) (⇑shift.symm) := shift.apply_symm_apply
  have inverse_pres := MeasurePreserving.symm shift pres
  have duration_pos := (ae_restrict_iff' wall_meas).1 (returnTime_pos_ae pres wall_meas)
  have recurrent_prior : ∀ᵐ x ∂μ, ∀ j : ℕ,
      ((⇑shift.symm)^[j]) x ∈ wall → 0 < returnTime shift wall (((⇑shift.symm)^[j]) x) :=
    ae_all_iff.2 fun j => (inverse_pres.iterate j).quasiMeasurePreserving.ae duration_pos
  filter_upwards [recurrent_prior] with x recurrence
  constructor
  · intro in_tower
    obtain ⟨n, hn⟩ := mem_iUnion.1 in_tower
    obtain ⟨j, y, hy, xy⟩ := mem_iUnion.1 hn
    refine mem_iUnion.2 ⟨j.val, ?_⟩
    change ((⇑shift.symm)^[j.val]) x ∈ wall
    rw [← xy, to_previous.iterate j.val y]
    exact hy.1
  · intro in_past
    have exists_wall : ∃ j : ℕ, ((⇑shift.symm)^[j]) x ∈ wall := mem_iUnion.1 in_past
    let j := Nat.find exists_wall
    let y := ((⇑shift.symm)^[j]) x
    have visits : y ∈ wall := Nat.find_spec exists_wall
    have pos : 0 < returnTime shift wall y := recurrence j visits
    have exists_piece : ∃ n, y ∈ returnPiece shift wall n := by
      by_contra missing
      rw [returnTime, dite_eq_right missing] at pos
      omega
    obtain ⟨n, hn⟩ := exists_piece
    have returns : ((⇑shift)^[j]) y = x := to_current.iterate j x
    have before_return : j < n + 1 := by
      by_contra! at_least
      let earlier := j - (n + 1)
      let z := ((⇑shift)^[n + 1]) y
      have z_earlier : ((⇑shift)^[earlier]) z = x := by
        dsimp only [z]
        rw [← iterate_add_apply, show earlier + (n + 1) = j by dsimp only [earlier]; omega]
        exact returns
      have z_predecessor := congrArg ((⇑shift.symm)^[earlier]) z_earlier
      rw [to_previous.iterate earlier z] at z_predecessor
      have earlier_wall : ((⇑shift.symm)^[earlier]) x ∈ wall := z_predecessor ▸ hn.2.1
      exact Nat.find_min exists_wall (show earlier < j by dsimp only [earlier]; omega) earlier_wall
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨j, before_return⟩, y, hn, returns⟩⟩

/-- Wall-to-site averaging on the finite runs, with no normalization
required. For a probability law and a wall event of mass ρ, the right
side is ρ times the conditional wall average weighted by the run length. -/
theorem wall_to_site_lintegral [IsFiniteMeasure μ]
    (pres : MeasurePreserving shift μ μ) (emb : MeasurableEmbedding shift)
    (wall_meas : MeasurableSet wall) (g : ℕ → ℝ≥0∞) :
    (∫⁻ x in ⋃ n, runSites shift wall n, g (siteLength shift wall x) ∂μ) =
      ∫⁻ x in wall, (returnTime shift wall x : ℝ≥0∞) * g (returnTime shift wall x) ∂μ := by
  have run_disjoint : Pairwise (Disjoint on runSites shift wall) := fun _ _ neq =>
    Set.disjoint_left.2 fun _ hm hn => neq (runSites_unique emb.injective hm hn)
  have piece_disjoint : Pairwise (Disjoint on returnPiece shift wall) := by
    intro m n neq
    exact Set.disjoint_left.2 fun x hm hn => neq (by
      have times := (returnTime_on_piece hm).symm.trans (returnTime_on_piece hn)
      omega)
  have piece_meas := measurable_returnPiece pres.measurable wall_meas
  have cover : (⋃ n, returnPiece shift wall n) =ᵐ[μ] wall := by
    have returns := (ae_restrict_iff' wall_meas).1 (returnTime_pos_ae pres wall_meas)
    filter_upwards [returns] with x positive
    constructor
    · intro h
      obtain ⟨_, hp⟩ := mem_iUnion.1 h
      exact hp.1
    · intro hx
      classical
      by_contra absent
      have none : ¬ ∃ n, x ∈ returnPiece shift wall n := fun ⟨n, hn⟩ => absent (mem_iUnion.2 ⟨n, hn⟩)
      have time_zero : returnTime shift wall x = 0 := by rw [returnTime, dite_eq_right none]
      exact (Nat.ne_of_gt (positive hx)) time_zero
  calc
    (∫⁻ x in ⋃ n, runSites shift wall n, g (siteLength shift wall x) ∂μ) =
        ∑' n, g (n + 1) * μ (runSites shift wall n) := by
      rw [lintegral_iUnion (measurable_runSites emb wall_meas) run_disjoint]
      congr 1
      funext n
      have pointwise : (fun x => g (siteLength shift wall x)) =ᵐ[μ.restrict (runSites shift wall n)]
          fun _ => g (n + 1) := by
        filter_upwards [ae_restrict_mem (measurable_runSites emb wall_meas n)] with x hx
        rw [siteLength_on_runSites emb.injective hx]
      rw [lintegral_congr_ae pointwise, lintegral_const, Measure.restrict_apply_univ]
    _ = ∑' n, (((n + 1 : ℕ) : ℝ≥0∞) * g (n + 1)) * μ (returnPiece shift wall n) := by
      congr 1
      funext n
      rw [measure_runSites pres emb wall_meas]
      ac_rfl
    _ = ∫⁻ x in ⋃ n, returnPiece shift wall n, (returnTime shift wall x : ℝ≥0∞) *
        g (returnTime shift wall x) ∂μ := by
      rw [lintegral_iUnion piece_meas piece_disjoint]
      congr 1
      funext n
      have pointwise : (fun x => (returnTime shift wall x : ℝ≥0∞) * g (returnTime shift wall x))
          =ᵐ[μ.restrict (returnPiece shift wall n)]
          fun _ => ((n + 1 : ℕ) : ℝ≥0∞) * g (n + 1) := by
        filter_upwards [ae_restrict_mem (piece_meas n)] with x hx
        rw [returnTime_on_piece hx]
      rw [lintegral_congr_ae pointwise, lintegral_const, Measure.restrict_apply_univ]
    _ = _ := by rw [Measure.restrict_congr_set cover]

/-- In an invertible stationary system the site side can be integrated
over all sites with any wall in their past. -/
theorem wall_to_past_site_lintegral [IsFiniteMeasure μ]
    (shift : Ω ≃ᵐ Ω) (pres : MeasurePreserving shift μ μ)
    (wall_meas : MeasurableSet wall) (g : ℕ → ℝ≥0∞) :
    (∫⁻ x in ⋃ j : ℕ, ((⇑shift.symm)^[j]) ⁻¹' wall, g (siteLength shift wall x) ∂μ) =
      ∫⁻ x in wall, (returnTime shift wall x : ℝ≥0∞) * g (returnTime shift wall x) ∂μ := by
  rw [← Measure.restrict_congr_set (finiteRunSites_ae_pastWall shift pres wall_meas)]
  exact wall_to_site_lintegral pres shift.measurableEmbedding wall_meas g

/-- The normalized form of wall-to-site averaging. The leading factor is
the wall mass, which is the wall density for a probability law. -/
theorem wall_to_past_site_conditional_lintegral [IsFiniteMeasure μ]
    (shift : Ω ≃ᵐ Ω) (pres : MeasurePreserving shift μ μ)
    (wall_meas : MeasurableSet wall) (wall_pos : μ wall ≠ 0) (g : ℕ → ℝ≥0∞) :
    (∫⁻ x in ⋃ j : ℕ, ((⇑shift.symm)^[j]) ⁻¹' wall, g (siteLength shift wall x) ∂μ) =
      μ wall * ∫⁻ x, (returnTime shift wall x : ℝ≥0∞) * g (returnTime shift wall x)
        ∂((μ wall)⁻¹ • μ.restrict wall) := by
  rw [wall_to_past_site_lintegral shift pres wall_meas g, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel wall_pos (measure_ne_top μ wall), one_mul]

/-- Kac's identity for the wall event. The integral of its return time
is the mass of sites that have a wall in their past. -/
theorem integral_returnTime_eq_pastWall_mass [IsFiniteMeasure μ]
    (shift : Ω ≃ᵐ Ω) (pres : MeasurePreserving shift μ μ) (wall_meas : MeasurableSet wall) :
    (∫⁻ x in wall, (returnTime shift wall x : ℝ≥0∞) ∂μ) =
      μ (⋃ j : ℕ, ((⇑shift.symm)^[j]) ⁻¹' wall) := by
  simpa only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] using
    (wall_to_past_site_lintegral shift pres wall_meas (fun _ => 1)).symm

/-- The same wall-to-site identity for real functions with finite
absolute integrals on both sides. -/
theorem wall_to_past_site_integral [IsFiniteMeasure μ]
    (shift : Ω ≃ᵐ Ω) (pres : MeasurePreserving shift μ μ)
    (wall_meas : MeasurableSet wall) (g : ℕ → ℝ)
    (site_integrable : Integrable (fun x => g (siteLength shift wall x))
      (μ.restrict (⋃ j : ℕ, ((⇑shift.symm)^[j]) ⁻¹' wall)))
    (wall_integrable : Integrable (fun x => (returnTime shift wall x : ℝ) * g (returnTime shift wall x))
      (μ.restrict wall)) :
    (∫ x in ⋃ j : ℕ, ((⇑shift.symm)^[j]) ⁻¹' wall, g (siteLength shift wall x) ∂μ) =
      ∫ x in wall, (returnTime shift wall x : ℝ) * g (returnTime shift wall x) ∂μ := by
  have positive := wall_to_past_site_lintegral shift pres wall_meas (fun n => ENNReal.ofReal (g n))
  have negative := wall_to_past_site_lintegral shift pres wall_meas (fun n => ENNReal.ofReal (-g n))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part site_integrable,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part wall_integrable]
  simp_rw [← mul_neg, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [positive, negative]

end Measure
end Dipolar.WallAverage

#print axioms Dipolar.WallAverage.siteLength_on_runSites
#print axioms Dipolar.WallAverage.measure_runSites
#print axioms Dipolar.WallAverage.finiteRunSites_ae_pastWall
#print axioms Dipolar.WallAverage.wall_to_site_lintegral
#print axioms Dipolar.WallAverage.wall_to_past_site_lintegral
#print axioms Dipolar.WallAverage.wall_to_past_site_conditional_lintegral
#print axioms Dipolar.WallAverage.integral_returnTime_eq_pastWall_mass
#print axioms Dipolar.WallAverage.wall_to_past_site_integral
