module

public import Lattice.Pattern

/-!
# A quantitative nested-level surrogate for finite rows

Deleting a least-frequency column preserves the level-set statistic
exactly up to its last marginal. A row pays an error only when it
contains that column and misses a more frequent column.
-/

@[expose] public section
noncomputable section
open Set Finset
open scoped Classical BigOperators
namespace Lattice.PatternSort

variable {G : Type*} [DecidableEq G]

def count (W : Finset G) (P : G → Finset G) (a : G) : ℕ :=
  (W.filter fun e => a ∈ P e).card

def cross (W : Finset G) (P : G → Finset G) (a b : G) : ℕ :=
  (W.filter fun e => a ∈ P e ∧ b ∉ P e).card

def discordance (W B : Finset G) (P : G → Finset G) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, (min (cross W P a b) (cross W P b a):ℝ)

def levels (q : Finset G → ℝ) (B : Finset G) (c : G → ℕ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, q (B.filter fun a => j < c a)

theorem count_le (W : Finset G) (P : G → Finset G) (a : G) : count W P a ≤ W.card :=
  card_filter_le _ _

theorem count_eq (W : Finset G) (P : G → Finset G) (a b : G) :
    count W P a = cross W P a b + (W.filter fun e => a ∈ P e ∧ b ∈ P e).card := by
  have h := card_filter_add_card_filter_not (s := W.filter fun e => a ∈ P e)
    (fun e => b ∈ P e)
  simp only [filter_filter] at h
  unfold count cross
  omega

theorem cross_le_cross {W : Finset G} {P : G → Finset G} {a b : G}
    (h : count W P a ≤ count W P b) : cross W P a b ≤ cross W P b a := by
  have h1 := count_eq W P a b
  have h2 := count_eq W P b a
  have he : (W.filter fun e => a ∈ P e ∧ b ∈ P e) =
      W.filter fun e => b ∈ P e ∧ a ∈ P e := by ext e; simp [and_comm]
  rw [he] at h1
  omega

theorem count_erase (W : Finset G) (P : G → Finset G) {a b : G} (h : b ≠ a) :
    count W (fun e => (P e).erase a) b = count W P b := by simp [count,h]

theorem cross_erase (W : Finset G) (P : G → Finset G) {a b c : G} (hb : b ≠ a)
    (hc : c ≠ a) : cross W (fun e => (P e).erase a) b c = cross W P b c := by
  simp [cross,hb,hc]

theorem levels_min (q : Finset G → ℝ) (B : Finset G) (c : G → ℕ) (N : ℕ)
    {a : G} (_ha : a ∈ B) (h : ∀ b ∈ B, c a ≤ c b) (hN : c a ≤ N) :
    levels q B c N = levels q (B.erase a) c N + (c a:ℝ)*(q B-q (B.erase a)) := by
  have he (j : ℕ) : q (B.filter fun b => j<c b) =
      q ((B.erase a).filter fun b => j<c b) + if j<c a then q B-q (B.erase a) else 0 := by
    by_cases hj : j<c a
    · have hB : B.filter (fun b => j<c b) = B :=
        filter_true_of_mem fun b hb => hj.trans_le (h b hb)
      have hE : (B.erase a).filter (fun b => j<c b) = B.erase a :=
        filter_true_of_mem fun b hb => hj.trans_le (h b (mem_of_mem_erase hb))
      rw [hB,hE,ite_eq_left hj]
      ring
    · have hE : B.filter (fun b => j<c b) = (B.erase a).filter (fun b => j<c b) := by
        ext b
        simp only [mem_filter,mem_erase]
        constructor
        · intro hb
          refine ⟨⟨fun e => hj (e ▸ hb.2),hb.1⟩,hb.2⟩
        · exact fun hb => ⟨hb.1.2,hb.2⟩
      rw [hE,ite_eq_right hj,add_zero]
  unfold levels
  simp_rw [he,Finset.sum_add_distrib,sum_ite,Finset.sum_const_zero,add_zero]
  have hR : (range N).filter (fun j => j<c a) = range (c a) := by
    ext j
    simp only [mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hj => ⟨hj.trans_le hN,hj⟩⟩
  rw [hR,Finset.sum_const,card_range,nsmul_eq_mul]

theorem row_error {q : Finset G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {B S : Finset G} (hS : S ⊆ B)
    (bound : ∀ T, T ⊆ B → |q T| ≤ M) {a : G} (ha : a ∈ B) :
    |q S-q (S.erase a)-(if a ∈ S then q B-q (B.erase a) else 0)| ≤
      4*M*(∑ b ∈ B.erase a, if a ∈ S ∧ b ∉ S then (1:ℝ) else 0) := by
  by_cases h : a ∈ S
  · by_cases he : S = B
    · subst S
      rw [ite_eq_left ha,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)
    · have hbad : ∃ b ∈ B.erase a, b ∉ S := by
        by_contra! hh
        apply he
        apply Finset.Subset.antisymm hS
        intro b hb
        by_cases hab : b=a
        · simpa [hab] using h
        · exact hh b (mem_erase.mpr ⟨hab,hb⟩)
      obtain ⟨b,hb,hbs⟩ := hbad
      have h1 : 1 ≤ ∑ b ∈ B.erase a, if a ∈ S ∧ b ∉ S then (1:ℝ) else 0 := by
        have j := single_le_sum (f := fun b => if a ∈ S ∧ b ∉ S then (1:ℝ) else 0)
          (fun i _ => by split <;> positivity) hb
        simpa [h,hbs] using j
      rw [ite_eq_left h]
      calc
        _ ≤ |q S-q (S.erase a)|+|q B-q (B.erase a)| := abs_sub _ _
        _ ≤ (M+M)+(M+M) := add_le_add
          ((abs_sub _ _).trans (add_le_add (bound S hS) (bound _ (erase_subset _ _ |>.trans hS))))
          ((abs_sub _ _).trans (add_le_add (bound B Finset.Subset.rfl) (bound _ (erase_subset _ _))))
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 hM]
  · rw [erase_eq_of_notMem h,ite_eq_right h,sub_self,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)

theorem summed_error {q : Finset G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (W B : Finset G) (P : G → Finset G) (hP : ∀ e ∈ W, P e ⊆ B)
    (bound : ∀ T, T ⊆ B → |q T| ≤ M) {a : G} (ha : a ∈ B) :
    |(∑ e ∈ W,q (P e))-(∑ e ∈ W,q ((P e).erase a))-
      (count W P a:ℝ)*(q B-q (B.erase a))| ≤
      4*M*(∑ b ∈ B.erase a, (cross W P a b:ℝ)) := by
  have hsum : (∑ e ∈ W, if a ∈ P e then q B-q (B.erase a) else 0) =
      (count W P a:ℝ)*(q B-q (B.erase a)) := by
    simp [count,sum_ite,nsmul_eq_mul]
    ring
  rw [← hsum,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ e ∈ W, 4*M*(∑ b ∈ B.erase a, if a ∈ P e ∧ b ∉ P e then (1:ℝ) else 0) :=
      sum_le_sum fun e he => row_error hM (hP e he) bound ha
    _ = _ := by
      rw [← mul_sum,sum_comm]
      simp [cross]

theorem discordance_erase (W B : Finset G) (P : G → Finset G)
    {a : G} (ha : a ∈ B) (h : ∀ b ∈ B, count W P a ≤ count W P b) :
    discordance W (B.erase a) (fun e => (P e).erase a) +
      ∑ b ∈ B.erase a, (cross W P a b:ℝ) ≤ discordance W B P := by
  unfold discordance
  have he : (∑ b ∈ B.erase a, (cross W P a b:ℝ)) =
      ∑ b ∈ B.erase a, (min (cross W P a b) (cross W P b a):ℝ) :=
    sum_congr rfl fun b hb => by
      exact (min_eq_left (by exact_mod_cast cross_le_cross (h b (mem_of_mem_erase hb)))).symm
  rw [he]
  have hh : (∑ b ∈ B.erase a, (min (cross W P a b) (cross W P b a):ℝ)) ≤
    ∑ b ∈ B, (min (cross W P a b) (cross W P b a):ℝ) :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
  have hsub : (∑ b ∈ B.erase a, ∑ c ∈ B.erase a,
      (min (cross W (fun e => (P e).erase a) b c) (cross W (fun e => (P e).erase a) c b):ℝ)) ≤
    ∑ b ∈ B.erase a, ∑ c ∈ B, (min (cross W P b c) (cross W P c b):ℝ) := by
    apply sum_le_sum
    intro b hb
    have hEq : (∑ c ∈ B.erase a, (min (cross W (fun e => (P e).erase a) b c)
        (cross W (fun e => (P e).erase a) c b):ℝ)) =
      ∑ c ∈ B.erase a, (min (cross W P b c) (cross W P c b):ℝ) := by
      apply sum_congr rfl
      intro c hc
      rw [cross_erase W P (mem_erase.mp hb).1 (mem_erase.mp hc).1,
        cross_erase W P (mem_erase.mp hc).1 (mem_erase.mp hb).1]
    rw [hEq]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
  rw [← sum_erase_add _ _ ha]
  exact add_le_add hsub hh

end Lattice.PatternSort
