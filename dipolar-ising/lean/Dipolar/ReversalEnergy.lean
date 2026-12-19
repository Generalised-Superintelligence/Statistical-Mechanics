module

public import Dipolar.TiedBackground

/-!
# Exact energy of an alternating rectangular reversal
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.PlaneEnergy
open Dipolar.StrongPlaquette Dipolar.PatternTable Dipolar.TiedBackground
open Dipolar.SpectralGap (sign sign_norm)
open Dipolar.RectangleFlip Dipolar.FiniteChange Dipolar.OpenHamiltonian
open Dipolar.IntervalPairs (pairs overlap)
namespace Dipolar.ReversalEnergy

variable {x y : Config} {p a i : Site} {m n : ℕ} {D R : Finset Site}

def internal (m n : ℕ) := ∑' a, coupling c₁ a * (pairs m a.1 * pairs n a.2)
def amount (m n : ℕ) := (m:ℝ)*n*CheckerSelection.single + 2*internal m n

theorem correlation (b : alternating x R) (h : i ∈ R) (k : a+i ∈ R) :
    spin i x * spin (a+i) x = neel a := by
  have t := b _ h _ k
  have e : neel (a+i) = neel a * neel i := by simp only [neel,Prod.fst_add,Prod.snd_add,sign_add]; ring
  have u : neel i ≠ 0 := by
    intro z
    have r := congrArg norm z
    rw [neel,norm_mul,sign_norm,sign_norm,norm_zero] at r
    norm_num at r
  rw [e,mul_comm (neel a),mul_assoc] at t
  rw [mul_left_cancel₀ u t,mul_assoc,spin_sq,mul_one]

theorem turn (f : reversal x y R) (h : i ∈ R) : spin i y = -spin i x := by
  have q := (f i).mpr h
  unfold spin
  cases r : y i <;> cases t : x i <;> norm_num <;> exact q (r.trans t.symm)

theorem site (f : reversal x y R) (b : alternating x R) (h : i ∈ R) (r : centered x)
    (a : Site) : term x y i a = -2 * mid x 0 a + if a+i ∈ R then 4 * neel a else 0 := by
  rw [term,turn f h,← r i a,mid]
  split
  · next k =>
    rw [turn f k,← correlation b h k]
    ring
  · next k =>
    have e : y (a+i) = x (a+i) := not_ne_iff.mp (mt (f _).mp k)
    rw [show spin (a+i) y = spin (a+i) x by simp [spin,e]]
    ring

theorem overlap_sum (p a : Site) (m n : ℕ) :
    (∑ i ∈ boxAt p m n, if a+i ∈ boxAt p m n then 4 * neel a else 0) =
      4 * (pairs m a.1 * pairs n a.2) := by
  rw [boxAt,sum_product]
  simp only [mem_product,Prod.fst_add,Prod.snd_add,ite_and,sum_ite_irrel,
    sum_const_zero,IntervalPairs.sum]
  rw [pairs,pairs,neel]
  ring

theorem loss_eq (f : reversal x y (boxAt p m n)) (b : alternating x (boxAt p m n))
    (r : centered x) (a : Site) : loss (boxAt p m n) x y a =
    -2 * ((m:ℝ)*n) * mid x 0 a + 4 * (pairs m a.1 * pairs n a.2) := by
  have t : (boxAt p m n).card = m*n := by
    simp [boxAt,card_product,Int.card_Ico]
  rw [loss,sum_congr rfl (fun i h => site f b h r a),sum_add_distrib,overlap_sum,
    sum_const,nsmul_eq_mul,t,Nat.cast_mul]
  ring

theorem pair_bound (m : ℕ) (k : ℤ) : ‖pairs m k‖ ≤ m := by
  rw [pairs,norm_mul,sign_norm,mul_one,Real.norm_natCast]
  exact_mod_cast Nat.sub_le m k.natAbs

theorem weighted_sum {g : Site → ℝ} {B : ℝ} (r : ∀ a, ‖g a‖ ≤ B) :
    Summable (fun a => coupling c₁ a * g a) := by
  apply ((coupling_sum c₁).norm.mul_right B).of_norm_bounded
  intro a
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (r _) (norm_nonneg _)

theorem summable (m n : ℕ) : Summable (fun a => coupling c₁ a * (pairs m a.1 * pairs n a.2)) := by
  apply weighted_sum (B := (m:ℝ)*n)
  intro a
  rw [norm_mul]
  exact mul_le_mul (pair_bound _ _) (pair_bound _ _) (norm_nonneg _) (by positivity)

theorem evaluate (v : family true c₁ x) (r : centered x) (g : Agrees D x y)
    (f : reversal x y (boxAt p m n)) (b : alternating x (boxAt p m n)) :
    difference c₁ D x y = amount m n := by
  have l : boxAt p m n ⊆ D := fun i h => by_contra fun k => (f i).mpr h (g _ k)
  have a : Agrees (boxAt p m n) x y := fun i h => not_ne_iff.mp (mt (f i).mp h)
  have e : Summable (fun a => coupling c₁ a * mid x 0 a) := by
    apply weighted_sum (B := 2)
    intro i
    rw [mid,norm_mul,spin_norm,one_mul]
    exact (norm_add_le _ _).trans (by rw [spin_norm,spin_norm]; norm_num)
  rw [BlockDefect.shrink _ l a,difference]
  simp_rw [loss_eq f b r,mul_add (coupling c₁ _),
    mul_left_comm (coupling c₁ _) (-2 * ((m:ℝ)*n)),mul_left_comm (coupling c₁ _) (4:ℝ)]
  rw [(e.mul_left _).tsum_add ((summable m n).mul_left _),tsum_mul_left,tsum_mul_left,
    TiedBackground.field v r,amount,internal,CheckerSelection.single]
  unfold c₁
  ring

end Dipolar.ReversalEnergy
