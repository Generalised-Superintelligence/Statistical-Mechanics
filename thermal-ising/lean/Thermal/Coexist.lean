module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
# The hard-exclusion pressure in the low-temperature expansion

Section 6 of the transition-curve paper uses the single-object activities to
approximate the log partition function of a finite gas with hard exclusion.
Here the allowed configurations are the independent subsets of a finite
conflict graph. The result holds for arbitrary nonnegative activities.

The reduction from spin configurations to these objects, the remaining pair
interactions, and the thermodynamic and contour-cutoff limits are separate.
-/

@[expose] public section

open scoped BigOperators

namespace Thermal.Coexist

variable {ι : Type*} [DecidableEq ι]

/-- A permitted set contains no distinct conflicting pair of objects. -/
def Compatible (conflict : ι → ι → Prop) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ conflict i j

noncomputable def configurations (conflict : ι → ι → Prop) (sites : Finset ι) :
    Finset (Finset ι) := by
  classical
  exact sites.powerset.filter (Compatible conflict)

omit [DecidableEq ι] in
@[simp] theorem mem_configurations {conflict : ι → ι → Prop} {s sites : Finset ι} :
    s ∈ configurations conflict sites ↔ s ⊆ sites ∧ Compatible conflict s := by
  classical
  simp [configurations]

/-- Partition function of the finite gas, including its empty configuration. -/
noncomputable def partition (conflict : ι → ι → Prop) (sites : Finset ι)
    (activity : ι → ℝ) : ℝ :=
  ∑ s ∈ configurations conflict sites, ∏ i ∈ s, activity i

omit [DecidableEq ι] in
@[simp] theorem partition_empty (conflict : ι → ι → Prop) (activity : ι → ℝ) :
    partition conflict ∅ activity = 1 := by
  classical
  have compatible : Compatible conflict ∅ := by simp [Compatible]
  have only_empty : configurations conflict ∅ = {∅} := by
    ext s
    simp [mem_configurations, Finset.subset_empty]
    rintro rfl
    exact compatible
  simp [partition, only_empty]

omit [DecidableEq ι] in
theorem partition_mono (conflict : ι → ι → Prop) (activity : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ activity i) {s t : Finset ι} (hst : s ⊆ t) :
    partition conflict s activity ≤ partition conflict t activity := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro c hc
    obtain ⟨h, hc⟩ := mem_configurations.mp hc
    exact mem_configurations.mpr ⟨h.trans hst, hc⟩
  · intro c _ _
    exact Finset.prod_nonneg fun i _ => nonneg i

omit [DecidableEq ι] in
theorem one_le_partition (conflict : ι → ι → Prop) (activity : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ activity i) (s : Finset ι) :
    1 ≤ partition conflict s activity := by
  simpa using partition_mono conflict activity nonneg (Finset.empty_subset s)

private theorem compatible_insert (conflict : ι → ι → Prop)
    (symm : ∀ ⦃i j⦄, conflict i j → conflict j i)
    {a : ι} {s : Finset ι} (absent : a ∉ s) :
    Compatible conflict (insert a s) ↔
      Compatible conflict s ∧ ∀ j ∈ s, ¬ conflict a j := by
  constructor
  · intro h
    refine ⟨fun i hi j hj hij => h i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj) hij, ?_⟩
    intro j hj
    exact h a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
      (fun e => absent (e.symm ▸ hj))
  · rintro ⟨h, noConflict⟩ i hi j hj different
    rcases Finset.mem_insert.mp hi with eq | hiS
    · subst i
      exact noConflict j ((Finset.mem_insert.mp hj).resolve_left different.symm)
    · rcases Finset.mem_insert.mp hj with eq | hjS
      · subst j
        exact fun bad => noConflict i hiS (symm bad)
      · exact h i hiS j hjS different

/-- Split configurations according to whether the distinguished object is present. -/
theorem partition_insert (conflict : ι → ι → Prop) [DecidableRel conflict]
    (symm : ∀ ⦃i j⦄, conflict i j → conflict j i)
    (activity : ι → ℝ) {a : ι} {s : Finset ι} (absent : a ∉ s) :
    partition conflict (insert a s) activity =
      partition conflict s activity +
        activity a * partition conflict (s.filter fun j => ¬ conflict a j) activity := by
  classical
  let rest := s.filter fun j => ¬ conflict a j
  have rest_sub : rest ⊆ s := Finset.filter_subset _ _
  have h_rest : ∀ {b : Finset ι}, b ∈ configurations conflict rest → a ∉ b :=
    fun hb ha => absent (rest_sub ((mem_configurations.mp hb).1 ha))
  have split :
      configurations conflict (insert a s) =
        configurations conflict s ∪ (configurations conflict rest).image (insert a) := by
    ext b
    simp only [mem_configurations, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hsub, compatible⟩
      by_cases contains : a ∈ b
      · right
        have erased : insert a (b.erase a) = b := Finset.insert_erase contains
        have hc : Compatible conflict (insert a (b.erase a)) := by rwa [erased]
        obtain ⟨smaller, avoids⟩ :=
          (compatible_insert conflict symm (Finset.notMem_erase a b)).mp hc
        refine ⟨b.erase a, ⟨?_, smaller⟩, erased⟩
        intro j hj
        obtain ⟨hne, hjb⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_insert.mp (hsub hjb)).resolve_left hne, avoids j hj⟩
      · exact Or.inl ⟨fun j hj =>
          (Finset.mem_insert.mp (hsub hj)).resolve_left (fun e => contains (e ▸ hj)),
          compatible⟩
    · rintro (⟨hsub, compatible⟩ | ⟨b, ⟨hsub, compatible⟩, rfl⟩)
      · exact ⟨fun j hj => Finset.mem_insert_of_mem (hsub hj), compatible⟩
      · have absent_b : a ∉ b := fun ha => absent (rest_sub (hsub ha))
        refine ⟨?_, (compatible_insert conflict symm absent_b).mpr
          ⟨compatible, fun j hj => (Finset.mem_filter.mp (hsub hj)).2⟩⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (rest_sub (hsub hj))
  have separate : Disjoint (configurations conflict s)
      ((configurations conflict rest).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro b hb hbi
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hbi
    exact absent ((mem_configurations.mp hb).1 (Finset.mem_insert_self a c))
  unfold partition
  rw [split, Finset.sum_union separate, Finset.sum_image]
  · rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.prod_insert (h_rest hb)]
  · intro b hb c hc h
    simpa [Finset.erase_insert, h_rest hb, h_rest hc] using
      congrArg (fun t : Finset ι => t.erase a) h

private theorem partition_erase_loss (conflict : ι → ι → Prop) [DecidableRel conflict]
    (symm : ∀ ⦃i j⦄, conflict i j → conflict j i)
    (activity : ι → ℝ) (nonneg : ∀ i, 0 ≤ activity i)
    {a : ι} {s : Finset ι} (member : a ∈ s) :
    partition conflict s activity - partition conflict (s.erase a) activity ≤
      activity a * partition conflict s activity := by
  have recurrence := partition_insert conflict symm activity (Finset.notMem_erase a s)
  rw [Finset.insert_erase member] at recurrence
  have filtered_sub : ((s.erase a).filter fun j => ¬ conflict a j) ⊆ s :=
    (Finset.filter_subset _ _).trans (Finset.erase_subset a s)
  conv_lhs => rw [recurrence, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (partition_mono conflict activity nonneg filtered_sub) (nonneg a)

private theorem partition_remove_loss (conflict : ι → ι → Prop) [DecidableRel conflict]
    (symm : ∀ ⦃i j⦄, conflict i j → conflict j i)
    (activity : ι → ℝ) (nonneg : ∀ i, 0 ≤ activity i)
    (banned : Finset ι) {sites : Finset ι} (subset : banned ⊆ sites) :
    partition conflict sites activity - partition conflict (sites \ banned) activity ≤
      (∑ i ∈ banned, activity i) * partition conflict sites activity := by
  induction banned using Finset.induction_on generalizing sites with
  | empty => simp
  | @insert a banned absent ih =>
      have member : a ∈ sites := subset (Finset.mem_insert_self a banned)
      have rest_subset : banned ⊆ sites.erase a := by
        intro i hi
        exact Finset.mem_erase.mpr
          ⟨fun eq => absent (eq ▸ hi), subset (Finset.mem_insert_of_mem hi)⟩
      have rest_eq : sites \ insert a banned = sites.erase a \ banned := by
        ext i
        simp [and_assoc, and_left_comm]
      have hsum : 0 ≤ ∑ i ∈ banned, activity i := Finset.sum_nonneg fun i _ => nonneg i
      rw [rest_eq, Finset.sum_insert absent, add_mul]
      calc
        _ = (partition conflict sites activity - partition conflict (sites.erase a) activity) +
            (partition conflict (sites.erase a) activity -
              partition conflict (sites.erase a \ banned) activity) := by ring
        _ ≤ activity a * partition conflict sites activity +
            (∑ i ∈ banned, activity i) * partition conflict (sites.erase a) activity :=
          add_le_add (partition_erase_loss conflict symm activity nonneg member) (ih rest_subset)
        _ ≤ _ := by
          have smaller : partition conflict (sites.erase a) activity ≤
              partition conflict sites activity :=
            partition_mono conflict activity nonneg (Finset.erase_subset a sites)
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left smaller hsum)

private theorem log_increment {x : ℝ} (nonneg : 0 ≤ x) :
    x - x ^ 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  have pos : 0 < 1 + x := by linarith
  have upper := Real.log_le_sub_one_of_pos pos
  have lower := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at lower
  have square : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]
    apply (le_div_iff₀ pos).mpr
    nlinarith [pow_nonneg nonneg 3]
  exact ⟨by linarith, by linarith⟩

/-- The error in replacing the hard-exclusion log partition function by the sum
of individual activities. The diagonal error uses the maximum activity, and
the exclusion error uses the largest sum over any neighborhood. -/
theorem hard_exclusion_pressure (conflict : ι → ι → Prop) [DecidableRel conflict]
    (symm : ∀ ⦃i j⦄, conflict i j → conflict j i)
    (activity : ι → ℝ) (nonneg : ∀ i, 0 ≤ activity i)
    (sites : Finset ι) {maxActivity neighborMass : ℝ}
    (max_bound : ∀ i ∈ sites, activity i ≤ maxActivity)
    (neighbors_bound : ∀ i ∈ sites,
      (∑ j ∈ sites.filter (conflict i), activity j) ≤ neighborMass) :
    0 ≤ (∑ i ∈ sites, activity i) - Real.log (partition conflict sites activity) ∧
      (∑ i ∈ sites, activity i) - Real.log (partition conflict sites activity) ≤
        (maxActivity + neighborMass) * ∑ i ∈ sites, activity i := by
  induction sites using Finset.induction_on with
  | empty => simp
  | @insert a sites absent ih =>
      have inserted : a ∈ insert a sites := Finset.mem_insert_self _ _
      have parent : sites ⊆ insert a sites := Finset.subset_insert _ _
      have hh := ih (fun i hi => max_bound i (parent hi)) (fun i hi =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ parent)
          (fun j _ _ => nonneg j)).trans (neighbors_bound i (parent hi)))
      let good := sites.filter (fun j => ¬ conflict a j)
      let bad := sites.filter (conflict a)
      let Z := partition conflict sites activity
      let Zgood := partition conflict good activity
      let x := activity a * (Zgood / Z)
      have Zpos : 0 < Z :=
        lt_of_lt_of_le zero_lt_one (one_le_partition conflict activity nonneg sites)
      have gpos : 0 < Zgood :=
        lt_of_lt_of_le zero_lt_one (one_le_partition conflict activity nonneg good)
      have gx : 0 ≤ x := mul_nonneg (nonneg a) (div_nonneg gpos.le Zpos.le)
      have x_le : x ≤ activity a := by
        calc
          x ≤ activity a * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one Zpos).mpr
              (partition_mono conflict activity nonneg (Finset.filter_subset _ _))) (nonneg a)
          _ = _ := mul_one _
      have sum_bad : (∑ j ∈ bad, activity j) ≤ neighborMass :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ parent)
          (fun j _ _ => nonneg j)).trans (neighbors_bound a inserted)
      have good_eq : sites \ bad = good := by
        ext j
        simp only [bad, good, Finset.mem_sdiff, Finset.mem_filter]
        tauto
      have loss := partition_remove_loss conflict symm activity nonneg bad (Finset.filter_subset _ _)
      rw [good_eq] at loss
      have ratio_loss : 1 - Zgood / Z ≤ neighborMass := by
        rw [← div_self Zpos.ne', ← sub_div, div_le_iff₀ Zpos]
        exact loss.trans (mul_le_mul_of_nonneg_right sum_bad Zpos.le)
      have x_loss : activity a - x ≤ activity a * neighborMass := by
        rw [show activity a - x = activity a * (1 - Zgood / Z) by dsimp [x]; ring]
        exact mul_le_mul_of_nonneg_left ratio_loss (nonneg a)
      have x_sq : x ^ 2 ≤ activity a * maxActivity := by
        rw [pow_two]
        exact mul_le_mul x_le (x_le.trans (max_bound a inserted)) gx (nonneg a)
      have log_eq : Real.log (partition conflict (insert a sites) activity) =
          Real.log Z + Real.log (1 + x) := by
        rw [partition_insert conflict symm activity absent]
        change Real.log (Z + activity a * Zgood) = _
        rw [show Z + activity a * Zgood = Z * (1 + x) by dsimp [x]; field_simp,
          Real.log_mul Zpos.ne' (by linarith : 1 + x ≠ 0)]
      rw [Finset.sum_insert absent, log_eq]
      obtain ⟨lower, upper⟩ := log_increment gx
      constructor
      · change 0 ≤ (_ + _) - (Real.log (partition conflict sites activity) + _)
        linarith [hh.1]
      · change (_ + _) - (Real.log (partition conflict sites activity) + _) ≤ _
        linarith [hh.2, show (maxActivity + neighborMass) *
          (activity a + ∑ i ∈ sites, activity i) =
            activity a * maxActivity + activity a * neighborMass +
            (maxActivity + neighborMass) * ∑ i ∈ sites, activity i by ring]

end Thermal.Coexist

namespace Thermal.Coexist

open Set

private theorem slope_bounds {f f' : ℝ → ℝ} {left right x y lower upper : ℝ}
    (cont : ContinuousOn f (Icc left right))
    (diff : ∀ t ∈ Ioo left right, HasDerivAt f (f' t) t)
    (lower_bound : ∀ t ∈ Ioo left right, lower ≤ f' t)
    (upper_bound : ∀ t ∈ Ioo left right, f' t ≤ upper)
    (hx : left ≤ x) (hy : y ≤ right) (ordered : x < y) :
    lower * (y - x) ≤ f y - f x ∧ f y - f x ≤ upper * (y - x) := by
  obtain ⟨t, ht, equation⟩ := exists_hasDerivAt_eq_slope f f' ordered
    (cont.mono fun p hp => ⟨hx.trans hp.1, hp.2.trans hy⟩)
    (fun p hp => diff p ⟨hx.trans_lt hp.1, hp.2.trans_le hy⟩)
  have interior : t ∈ Ioo left right := ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩
  have value := (eq_div_iff (sub_ne_zero.mpr ordered.ne')).mp equation
  rw [← value]
  exact ⟨mul_le_mul_of_nonneg_right (lower_bound t interior) (sub_nonneg.mpr ordered.le),
    mul_le_mul_of_nonneg_right (upper_bound t interior) (sub_nonneg.mpr ordered.le)⟩

/-- A positive derivative and a small mismatch at the previous cutoff root
produce a unique root in the current strip, with a displacement bound. -/
theorem crossing_in_strip {f f' : ℝ → ℝ} {center radius minSlope maxSlope mismatch : ℝ}
    (radius_pos : 0 < radius) (slope_pos : 0 < minSlope)
    (cont : ContinuousOn f (Icc (center - radius) (center + radius)))
    (diff : ∀ t ∈ Ioo (center - radius) (center + radius), HasDerivAt f (f' t) t)
    (lower_bound : ∀ t ∈ Ioo (center - radius) (center + radius), minSlope ≤ f' t)
    (upper_bound : ∀ t ∈ Ioo (center - radius) (center + radius), f' t ≤ maxSlope)
    (value_bound : |f center| ≤ mismatch) (inside : mismatch < minSlope * radius) :
    ∃ z, z ∈ Ioo (center - radius) (center + radius) ∧ f z = 0 ∧
      |z - center| ≤ mismatch / minSlope ∧
      ∀ w ∈ Icc (center - radius) (center + radius), f w = 0 → w = z := by
  have bound {x y : ℝ} (hx : center - radius ≤ x) (hy : y ≤ center + radius)
      (ordered : x < y) :=
    slope_bounds cont diff lower_bound upper_bound hx hy ordered
  have left : center - radius < center := by linarith
  have right : center < center + radius := by linarith
  have hleft := (bound le_rfl right.le left).1
  have hright := (bound left.le le_rfl right).1
  have fleft : f (center - radius) < 0 := by
    have h : center - (center - radius) = radius := by ring
    rw [h] at hleft
    linarith [(abs_le.mp value_bound).2]
  have fright : 0 < f (center + radius) := by
    have h : center + radius - center = radius := by ring
    rw [h] at hright
    linarith [(abs_le.mp value_bound).1]
  obtain ⟨z, hz, root⟩ := intermediate_value_Icc (left.le.trans right.le) cont
    (show 0 ∈ Icc (f (center - radius)) (f (center + radius)) from ⟨fleft.le, fright.le⟩)
  have hzopen : z ∈ Ioo (center - radius) (center + radius) := by
    constructor
    · exact lt_of_le_of_ne hz.1 (by intro eq; rw [← eq] at root; linarith)
    · exact lt_of_le_of_ne hz.2 (by intro eq; rw [eq] at root; linarith)
  have displacement : |z - center| ≤ mismatch / minSlope := by
    apply (le_div_iff₀ slope_pos).mpr
    rcases lt_trichotomy z center with h | rfl | h
    · rw [abs_of_neg (sub_neg.mpr h)]
      have hchange := (bound hz.1 right.le h).1
      rw [root] at hchange
      nlinarith [(abs_le.mp value_bound).2]
    · simp only [sub_self, abs_zero, zero_mul]
      exact (abs_nonneg (f z)).trans value_bound
    · rw [abs_of_pos (sub_pos.mpr h)]
      have hchange := (bound left.le hz.2 h).1
      rw [root] at hchange
      nlinarith [(abs_le.mp value_bound).1]
  refine ⟨z, hzopen, root, displacement, ?_⟩
  intro w hw wroot
  rcases lt_trichotomy w z with h | rfl | h
  · have hchange := (bound hw.1 hz.2 h).1
    rw [wroot, root, sub_self] at hchange
    exact ((mul_pos slope_pos (sub_pos.mpr h)).not_ge hchange).elim
  · rfl
  · have hchange := (bound hz.1 hw.2 h).1
    rw [wroot, root, sub_self] at hchange
    exact ((mul_pos slope_pos (sub_pos.mpr h)).not_ge hchange).elim

/-- At a pressure crossing near a strip center, the displaced root differs
from the negative central mismatch by the derivative error times its distance. -/
theorem crossing_linear_error {f f' : ℝ → ℝ} {center radius z error : ℝ}
    (center_mem : center ∈ Icc (center - radius) (center + radius))
    (cont : ContinuousOn f (Icc (center - radius) (center + radius)))
    (diff : ∀ t ∈ Ioo (center - radius) (center + radius), HasDerivAt f (f' t) t)
    (slope_error : ∀ t ∈ Ioo (center - radius) (center + radius), |f' t - 1| ≤ error)
    (z_mem : z ∈ Icc (center - radius) (center + radius)) (root : f z = 0) :
    |z - center + f center| ≤ error * |z - center| := by
  have lower (t) (ht : t ∈ Ioo (center - radius) (center + radius)) :
      1 - error ≤ f' t := by linarith [(abs_le.mp (slope_error t ht)).1]
  have upper (t) (ht : t ∈ Ioo (center - radius) (center + radius)) :
      f' t ≤ 1 + error := by linarith [(abs_le.mp (slope_error t ht)).2]
  rcases lt_trichotomy z center with h | rfl | h
  · have ⟨h₁, h₂⟩ := slope_bounds cont diff lower upper z_mem.1 center_mem.2 h
    rw [root] at h₁ h₂
    rw [abs_of_neg (sub_neg.mpr h)]
    apply abs_le.mpr
    constructor <;> nlinarith
  · simp [root]
  · have ⟨h₁, h₂⟩ := slope_bounds cont diff lower upper center_mem.1 z_mem.2 h
    rw [root] at h₁ h₂
    rw [abs_of_pos (sub_pos.mpr h)]
    apply abs_le.mpr
    constructor <;> nlinarith

end Thermal.Coexist

#print axioms Thermal.Coexist.hard_exclusion_pressure
#print axioms Thermal.Coexist.crossing_in_strip
#print axioms Thermal.Coexist.crossing_linear_error
