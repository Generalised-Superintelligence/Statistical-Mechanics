module

public import Lattice.PatternSortCore

/-! A finite sorting estimate with a universal constant. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Lattice.PatternSort

variable {G : Type*} [DecidableEq G]

theorem levels_congr (q : Finset G → ℝ) (B : Finset G) (c c' : G → ℕ) (N : ℕ)
    (h : ∀ a ∈ B, c a = c' a) :
    levels q B c N = levels q B c' N := by
  unfold levels
  apply sum_congr rfl
  intro j _
  congr 1
  ext a
  simp only [mem_filter]
  by_cases ha : a ∈ B
  · rw [h a ha]
  · simp [ha]

theorem sorting_levels {q : Finset G → ℝ} (q0 : q ∅ = 0) {M : ℝ} (hM : 0 ≤ M)
    (W B : Finset G) (P : G → Finset G) (hP : ∀ e ∈ W, P e ⊆ B)
    (bound : ∀ T, T ⊆ B → |q T| ≤ M) :
    |(∑ e ∈ W, q (P e))-levels q B (count W P) W.card| ≤
      4*M*discordance W B P := by
  induction B using Finset.strongInductionOn generalizing P with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hne
    · have hz : ∀ e ∈ W, q (P e) = 0 := fun e he => by
        rw [subset_empty.mp (hP e he),q0]
      simp [sum_eq_zero hz,levels,discordance,q0]
    obtain ⟨a,ha,hmin⟩ := exists_min_image B (count W P) hne
    let P' := fun e => (P e).erase a
    have hP' : ∀ e ∈ W, P' e ⊆ B.erase a := by
      intro e he b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨hne,hP e he hb⟩
    have hI := ih (B.erase a) (erase_ssubset ha) P' hP'
      (fun T hT => bound T (hT.trans (erase_subset _ _)))
    have hL := levels_min q B (count W P) W.card ha hmin (count_le W P a)
    have hQ := levels_congr q (B.erase a) (count W P) (count W P') W.card
      (fun b hb => (count_erase W P (mem_erase.mp hb).1).symm)
    have hE := summed_error hM W B P hP bound ha
    have hd := discordance_erase W B P ha hmin
    rw [hL,hQ]
    rw [show (∑ e ∈ W,q (P e))-(levels q (B.erase a) (count W P') W.card+
        (count W P a:ℝ)*(q B-q (B.erase a))) =
      ((∑ e ∈ W,q (P e))-(∑ e ∈ W,q (P' e))-
        (count W P a:ℝ)*(q B-q (B.erase a)))+
      ((∑ e ∈ W,q (P' e))-levels q (B.erase a) (count W P') W.card) by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 4*M*(∑ b ∈ B.erase a, (cross W P a b:ℝ)) +
        4*M*discordance W (B.erase a) P' := add_le_add hE hI
      _ ≤ _ := by
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [add_comm] using hd

omit [DecidableEq G] in
theorem cost_eq_levels (q : Finset G → ℝ) (q0 : q ∅ = 0) (B : Finset G)
    (c : G → ℕ) (N : ℕ) (hN : ∀ a ∈ B,c a ≤ N) :
    Pattern.cost q B (fun a => (c a:ℤ)) = levels q B c N := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  let S := (range N).map e
  unfold Pattern.cost levels
  rw [tsum_eq_sum (s:=S)]
  · rw [Finset.sum_map]
    apply sum_congr rfl
    intro j hj
    have hf : (B.filter fun a => e j < (c a:ℤ)) = B.filter fun a => j < c a := by
      ext a
      simp [e]
    rw [Pattern.row,hf,ite_eq_right (show ¬ e j < 0 by simp [e]),sub_zero]
  · intro n hn
    by_cases hneg : n<0
    · have hf : (B.filter fun a => n < (c a:ℤ)) = B :=
        filter_true_of_mem fun a ha => hneg.trans_le (Int.natCast_nonneg _)
      rw [Pattern.row,hf,ite_eq_left hneg,sub_self]
    · have hge : (N:ℤ) ≤ n := by
        by_contra hh
        have hnn : (n.toNat:ℤ) = n := Int.toNat_of_nonneg (le_of_not_gt hneg)
        apply hn
        exact mem_map.mpr ⟨n.toNat,mem_range.mpr (by omega),hnn⟩
      have hf : (B.filter fun a => n < (c a:ℤ)) = ∅ :=
        filter_false_of_mem fun a ha => not_lt.mpr (le_trans (by exact_mod_cast hN a ha) hge)
      rw [Pattern.row,hf,q0,ite_eq_right hneg,sub_zero]

theorem sorting {q : Finset G → ℝ} (q0 : q ∅ = 0) {M : ℝ} (hM : 0 ≤ M)
    (W B : Finset G) (P : G → Finset G) (hP : ∀ e ∈ W, P e ⊆ B)
    (bound : ∀ T, T ⊆ B → |q T| ≤ M) :
    |(∑ e ∈ W, q (P e))-Pattern.cost q B (fun a => (count W P a:ℤ))| ≤
      4*M*discordance W B P := by
  rw [cost_eq_levels q q0 B (count W P) W.card (fun a _ => count_le W P a)]
  exact sorting_levels q0 hM W B P hP bound

#print axioms sorting

end Lattice.PatternSort
