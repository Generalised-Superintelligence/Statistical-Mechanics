module

public import Lattice.PatternSort
public import Lattice.PatternCostCore
public import Lattice.PatternLossPool

/-! The sorting error for translated lattice patterns. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical BigOperators
open Lattice.Pattern
namespace Lattice.PatternSort

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem count_pool (W A B : Finset G) (h : G → G) (m : G)
    {a : G} (ha : a ∈ B) :
    (count W (fun e => pattern B h A (m+e)) a:ℤ) = pool W A (m+h a) := by
  unfold count pool
  apply congrArg (fun s : Finset G => (s.card:ℤ))
  ext e
  simp only [mem_filter,pattern,ha,true_and,add_right_comm m e (h a)]

omit [AddCommGroup G] in
theorem cost_congr (q : Finset G → ℝ) (B : Finset G) (c c' : G → ℤ)
    (h : ∀ a ∈ B, c a = c' a) : cost q B c = cost q B c' := by
  unfold cost
  apply tsum_congr
  intro n
  unfold row
  congr 2
  ext a
  simp only [mem_filter]
  by_cases ha : a ∈ B
  · rw [h a ha]
  · simp [ha]

theorem loss_eq_cross (W A B : Finset G) (h : G → G) (m : G)
    {a b : G} (ha : a ∈ B) (hb : b ∈ B) :
    loss W A (h b-h a) (m+h a) =
      2*(min (cross W (fun e => pattern B h A (m+e)) a b)
        (cross W (fun e => pattern B h A (m+e)) b a):ℝ) := by
  let P := fun e => pattern B h A (m+e)
  have hsum : (∑ e ∈ W, |hit A (m+h a+e+(h b-h a))-hit A (m+h a+e)|) =
      (cross W P a b:ℝ)+(cross W P b a:ℝ) := by
    have hp (e : G) : |hit A (m+h a+e+(h b-h a))-hit A (m+h a+e)| =
        (if a ∈ P e ∧ b ∉ P e then (1:ℝ) else 0)+
        (if b ∈ P e ∧ a ∉ P e then (1:ℝ) else 0) := by
      rw [show m+h a+e+(h b-h a)=m+e+h b by abel,
        show m+h a+e=m+e+h a by abel]
      simp only [P,pattern,mem_filter,ha,hb,true_and,hit]
      by_cases hA : m+e+h a ∈ A <;> by_cases hB : m+e+h b ∈ A <;> simp [hA,hB]
    simp_rw [hp,sum_add_distrib]
    simp [cross]
  have hc : (contrast W A (h b-h a) (m+h a):ℝ) = (count W P b:ℝ)-(count W P a:ℝ) := by
    unfold contrast
    rw [show m+h a+(h b-h a)=m+h b by abel,
      ← count_pool W A B h m hb,← count_pool W A B h m ha]
    push_cast
    rfl
  have ca : (count W P a:ℝ) = (cross W P a b:ℝ)+
      ((W.filter fun e => a ∈ P e ∧ b ∈ P e).card:ℝ) := by exact_mod_cast count_eq W P a b
  have cb : (count W P b:ℝ) = (cross W P b a:ℝ)+
      ((W.filter fun e => b ∈ P e ∧ a ∈ P e).card:ℝ) := by exact_mod_cast count_eq W P b a
  have he : (W.filter fun e => b ∈ P e ∧ a ∈ P e) =
      W.filter fun e => a ∈ P e ∧ b ∈ P e := by ext e; simp [and_comm]
  rw [he] at cb
  change _ = 2*min (cross W P a b:ℝ) (cross W P b a:ℝ)
  rw [loss,hsum,hc,ca,cb]
  rcases le_total (cross W P a b:ℝ) (cross W P b a:ℝ) with hle|hle
  · rw [min_eq_left hle,abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right hle,abs_of_nonpos (by linarith)]
    ring

theorem local_sorting {q : Finset G → ℝ} (q0 : q ∅ = 0) {M : ℝ} (hM : 0 ≤ M)
    (W A B : Finset G) (h : G → G) (m : G)
    (bound : ∀ T, T ⊆ B → |q T| ≤ M) :
    |(∑ e ∈ W, localValue q B h A (m+e))-
      cost q B (fun a => contrast W A (h a) m)| ≤
      2*M*(∑ a ∈ B, ∑ b ∈ B, loss W A (h b-h a) (m+h a)) := by
  let P := fun e => pattern B h A (m+e)
  have hs := sorting q0 hM W B P (fun _ _ => filter_subset _ _) bound
  have hc : cost q B (fun a => (count W P a:ℤ)) =
      cost q B (fun a => pool W A (m+h a)) := cost_congr q B _ _ (fun a ha => count_pool W A B h m ha)
  have hlocal : (∑ e ∈ W, localValue q B h A (m+e)) =
      (∑ e ∈ W, q (P e))-(pool W A m:ℝ)*q B := by
    simp only [localValue,P,sum_sub_distrib,← sum_mul,PatternLoss.pool_real]
  rw [hc] at hs
  rw [hlocal,show (fun a => contrast W A (h a) m) = (fun a => pool W A (m+h a)-pool W A m) by rfl,
    Pattern.cost_shift q q0 B]
  have he : (∑ a ∈ B, ∑ b ∈ B, loss W A (h b-h a) (m+h a)) = 2*discordance W B P := by
    unfold discordance
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    exact sum_congr rfl (fun b hb => loss_eq_cross W A B h m ha hb)
  rw [he,sub_sub_sub_cancel_right]
  exact hs.trans_eq (by ring)

#print axioms local_sorting

end Lattice.PatternSort
