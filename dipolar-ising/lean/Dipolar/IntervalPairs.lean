module

public import Dipolar.WindowMinimum

/-!
# Counting pairs at a given separation
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SpectralGap (sign sign_eq sign_neg sign_zero sign_norm)
open Dipolar.PlaneEnergy (sign_add sign_square)
open Dipolar.WindowIdentity
namespace Dipolar.IntervalPairs

def overlap (m : ℕ) (k : ℤ) := m - k.natAbs
def pairs (m : ℕ) (k : ℤ) := (overlap m k : ℝ) * sign k
def loss (m : ℕ) (k : ℤ) := pairs m k - m * sign k

theorem card (b : ℤ) (m : ℕ) (k : ℤ) :
    ((Ico b (b+m)).filter fun i => k+i ∈ Ico b (b+m)).card = overlap m k := by
  have e : ((Ico b (b+m)).filter fun i => k+i ∈ Ico b (b+m)) =
      Ico (max b (b-k)) (min (b+m) (b+m-k)) := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  rw [e,Int.card_Ico,overlap]
  omega

theorem sum (b : ℤ) (m : ℕ) (k : ℤ) (r : ℝ) :
    (∑ i ∈ Ico b (b+m), if k+i ∈ Ico b (b+m) then r else 0) = overlap m k * r := by
  rw [← sum_filter,sum_const,card,nsmul_eq_mul]

theorem formula (m : ℕ) (k : ℤ) : loss m k = -(min m k.natAbs : ℕ) * sign k := by
  have h : (overlap m k:ℝ) + (min m k.natAbs : ℕ) = m := by
    exact_mod_cast (show overlap m k + min m k.natAbs = m by unfold overlap; omega)
  rw [loss,pairs]
  linear_combination sign k * h

theorem zero (m : ℕ) : loss m 0 = 0 := by simp [formula]

theorem bound (m : ℕ) (k : ℤ) : ‖loss m k‖ ≤ m := by
  rw [formula,norm_mul,sign_norm,mul_one,norm_neg,Real.norm_natCast]
  exact_mod_cast min_le_left m k.natAbs

theorem row (m : ℕ) (j : ℤ) (g : ℤ → ℝ) :
    HasSum (fun k => if k+j ∈ Ico 0 (m:ℤ) then g k else 0)
      (∑ i ∈ Ico 0 (m:ℤ), g (i-j)) := by
  have r : (∑ i ∈ Ico 0 (m:ℤ), g (i-j)) =
      ∑ k ∈ Ico (-j) (m-j), if k+j ∈ Ico 0 (m:ℤ) then g k else 0 := by
    refine sum_bij (fun i _ => i-j) ?_ ?_ ?_ ?_
    · intro i h
      rw [mem_Ico] at h ⊢
      omega
    · intro i _ l _ e
      omega
    · intro k h
      rw [mem_Ico] at h
      exact ⟨k+j,mem_Ico.mpr (by omega),add_sub_cancel_right k j⟩
    · intro i h
      simp [h]
  rw [r]
  exact hasSum_sum_of_ne_finset_zero fun k h => ite_eq_right (by
    rw [mem_Ico] at h ⊢
    omega)

theorem series (m : ℕ) (g : ℤ → ℝ) :
    HasSum (fun k => (overlap m k:ℝ) * g k) (window m g) := by
  have u := hasSum_sum (s := Ico 0 (m:ℤ)) (fun j _ => row m j g)
  have t (k : ℤ) : (∑ j ∈ Ico 0 (m:ℤ), if k+j ∈ Ico 0 (m:ℤ) then g k else 0) =
      overlap m k * g k := by simpa only [zero_add] using sum 0 m k (g k)
  simp only [t] at u
  rw [sum_comm] at u
  simpa only [Int.Ico_eq_finset_map,sub_zero,Int.toNat_natCast,sum_map,
    Function.Embedding.trans_apply,Nat.castEmbedding_apply,addLeftEmbedding_apply,zero_add,window] using u

theorem gaussian_loss {q : ℝ} (p : 0 < q) (l : q < 1) (m : ℕ) :
    HasSum (fun k => gaussian q k * loss m k) (WindowMinimum.excess q m) := by
  have e := (series m (twisted (gaussian q))).sub
    ((cosine_sum (gaussian_sum p l) (fun k => k*π)).hasSum.mul_left (m:ℝ))
  apply e.congr_fun
  intro k
  rw [loss,pairs,twisted,sign_eq]
  ring

end Dipolar.IntervalPairs
