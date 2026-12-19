module

public import Dipolar.LayerNarrow

/-!
# An explicit vertical budget from the short and long coefficients
-/

@[expose] public section
noncomputable section
open Finset Dipolar.HermiteWeights Dipolar.TriangleLift
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open Dipolar.MixedAxis (reserve)
open scoped Classical
namespace Dipolar.HeatReserve

def value (i : ℕ) := 2/(i:ℝ)^2

variable {h j N : ℕ}

theorem tail (h : ℕ) (e : 3*N+2 ≤ h) :
    4 / (h+1:ℝ) ≤ ∑ i ∈ Ico (N+1) (h+1), value i := by
  let f (i : ℕ) := 2/(i:ℝ)
  have l : ∑ i ∈ Ico (N+1) (h+1), (f i - f (i+1)) = f (N+1) - f (h+1) := by
    have u := sum_Ico_sub f (by omega : N+1 ≤ h+1)
    rw [sum_sub_distrib] at u ⊢
    linarith only [u]
  have z : 3*((N:ℝ)+1) ≤ h+1 := by exact_mod_cast (by omega : 3*(N+1) ≤ h+1)
  have d : 6 / (h+1:ℝ) ≤ f (N+1) := by unfold f;rw [Nat.cast_succ];field_simp;linarith
  have p : 4 / (h+1:ℝ) ≤ f (N+1) - f (h+1) := by
    rw [show f (h+1) = 2 / (h+1:ℝ) by simp [f]]
    simp only [div_eq_mul_inv] at d ⊢
    linarith only [d]
  rw [← l] at p
  refine p.trans (sum_le_sum fun i e => ?_)
  have a := (mem_Ico.mp e).1
  have r : 0 < (i:ℝ) := by exact_mod_cast (by omega : 0 < i)
  unfold value f
  rw [Nat.cast_succ]
  field_simp
  linarith

theorem step_le (i j : ℕ) : step j i ≤ 1 := by unfold step;split <;> norm_num

theorem long (a : 20 ≤ h) (j : ℕ) :
    (∑ i ∈ HermiteWeights.long h, H h i *
      (step j (small (TriangleLift.split h) i) + step j (TriangleLift.split h i))) ≤
      h * ((202/100)/width h^2) := by
  have e (i : ℕ) (u : i ∈ HermiteWeights.long h) : H h i ≤ (101/100)/width h^2 := by
    obtain ⟨l,r⟩ := mem_Ico.mp u
    have p : 1 ≤ 2*h+1-i := by omega
    have z : 2*h+1-i ≤ h := by omega
    have w := LayerCrossing.distant p z a
    rw [show 2*h+1-(2*h+1-i) = i by omega] at w
    exact w.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (WideEnclosure.grid p z).2.le) (sq_nonneg _))
  have k (i : ℕ) (u : i ∈ HermiteWeights.long h) :
      H h i * (step j (small (TriangleLift.split h) i) + step j (TriangleLift.split h i))
        ≤ (202/100)/width h^2 := by
    have b := HermiteWeights.positive h (show 1 ≤ i by have := mem_Ico.mp u;omega)
    have d := mul_le_mul_of_nonneg_left (add_le_add (step_le (small (TriangleLift.split h) i) j)
      (step_le (TriangleLift.split h i) j)) b
    simp only [div_eq_mul_inv] at d ⊢
    exact d.trans (by simpa only [div_eq_mul_inv] using
      (show H h i * (1+1) ≤ (202/100)/width h^2 by
        have t := e i u
        simp only [div_eq_mul_inv] at t ⊢
        linarith only [t]))
  have z := sum_le_sum (s:=HermiteWeights.long h) k
  rwa [sum_const,nsmul_eq_mul,HermiteWeights.long,Nat.card_Ico,
    show 2*h+1-(h+1) = h by omega] at z

theorem close (a : 20 ≤ h) (j : ℕ) :
    (∑ i ∈ short h, value i * step j i) - h * ((151/100)/width h^2) ≤
      ∑ i ∈ short h, H h i * step j i := by
  have t (i : ℕ) (e : i ∈ short h) : value i * step j i - (151/100)/width h^2 ≤
      H h i * step j i := by
    obtain ⟨p,v⟩ := mem_Ico.mp e
    rw [step,value]
    split
    · simpa using LayerCrossing.between p (by omega) a
    simp only [mul_zero,zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have z := sum_le_sum (s:=short h) t
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,show (short h).card = h by simp [short]] at z

theorem budget (a : 20 ≤ h) (b : 3*N+2 ≤ h) {r : ℕ} (u : r < N) :
    ∑ i ∈ range N with r < i, value (i+1) ≤ reserve h (r+1) := by
  have l := close a (r+1)
  have g : ∑ i ∈ short h, value i * step (r+1) i =
      (∑ i ∈ range N with r < i, value (i+1)) + ∑ i ∈ Ico (N+1) (h+1), value i := by
    unfold short
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ N+1) (by omega : N+1 ≤ h+1),
      ← show short N = Ico 1 (N+1) by rfl,LayerCrossing.initial,sum_filter]
    congr 1
    · exact sum_congr rfl fun i _ => by simp [step]
    exact sum_congr rfl fun i e => by
      have t := (mem_Ico.mp e).1
      simp [step,show r+1 < i by omega]
  rw [g] at l
  have z := dim h
  have q : (h:ℝ) * ((151/100)/width h^2) + (h:ℝ) * ((202/100)/width h^2) ≤ 4/(h+1:ℝ) := by
    field_simp;unfold width;nlinarith [Nat.cast_nonneg (α:=ℝ) h]
  rw [reserve,balance]
  linarith only [q,l,long a (r+1),tail h b]

end Dipolar.HeatReserve
