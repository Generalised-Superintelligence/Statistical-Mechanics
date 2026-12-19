module

public import Dipolar.TriangleLift

/-!
# Exact tails of the three-spin lift

The index i = 2h+1-n reverses the long block of coefficients.
The floor in the choice of triangle produces two upper cutoffs.
All six resulting sums have the same summand and start at one.
-/

@[expose] public section
noncomputable section
open Finset
open Dipolar.HermiteWeights Dipolar.TriangleLift
open Dipolar.SineBlock (coeff)
open Dipolar.EdgeAverage (Average)

namespace Dipolar.WeightTails

def cut (L : ℕ) := (4*L-1)/3
def A (h L : ℕ) := min h (cut L)
def B (h L : ℕ) := min h (4*L)
def total (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ short n, f i
def contrast (h L : ℕ) (f : ℕ → ℝ) :=
  total (h+L) f - total h f + 2*total L f + 2*total (L-1) f -
    total (A h L) f - total (B h L) f

def atom (h : ℕ) (r : ℝ) (i : ℕ) := (r^(2*h-i)-r^(2*h+i))/scale h r
def tails (h L : ℕ) (r : ℝ) := contrast h L (atom h r)
def balance (h L : ℕ) := TriangleLift.balance h (TriangleLift.split h) (step (h-L))

variable {h i j n L : ℕ} {r : ℝ}

theorem single (p : 0 < r) (w : 1 ≤ n) (e : j ≤ 2*h+1) :
    r^(2*h+1-j)*HermiteWeights.block r j n / (r * scale h r) = atom h r (j-n) := by
  have a : 0 < scale h r := lt_of_lt_of_le zero_lt_one (scale_ge _ p.le)
  by_cases b : n < j
  · rw [HermiteWeights.block,ite_eq_left b,coeff,atom,div_eq_div_iff (by positivity)
      (by positivity),mul_sub,← pow_add,← pow_add,
      show 2*h+1-j+n = 2*h-(j-n)+1 by omega,
      show 2*h+1-j+(2*j-n) = 2*h+(j-n)+1 by omega,
      pow_succ,pow_succ r (2*h+(j-n))]
    ring
  · simp [HermiteWeights.block,b,atom,Nat.sub_eq_zero_of_le (le_of_not_gt b)]

theorem components (h : ℕ) (p : 0 < r) (w : 1 ≤ n) :
    raw h n r = atom h r (2*h+1-n) +
      2*atom h r (h+1-n) + 2*atom h r (h-n) := by
  rw [← single p w (by omega : 2*h+1 ≤ 2*h+1),← single p w (by omega : h+1 ≤ 2*h+1),
    ← single p w (by omega : h ≤ 2*h+1),Nat.sub_self,pow_zero,one_mul,
    show 2*h+1-(h+1) = h by omega,show 2*h+1-h = h+1 by omega,raw]
  ring

theorem reflect {a b c : ℕ} (f : ℕ → ℝ) (d : b ≤ c+1) :
    ∑ i ∈ Ico a b, f (c-i) = ∑ i ∈ Ico (c+1-b) (c+1-a), f i := by
  apply sum_bij (fun i _ => c-i)
  · intro i hi; simp only [mem_Ico] at *;omega
  · intro i hi j hj e; simp only [mem_Ico] at *;omega
  · intro j hj
    refine ⟨c-j,?_,?_⟩ <;> simp only [mem_Ico] at * <;> omega
  · exact fun _ _ => rfl

theorem trim (f : ℕ → ℝ) (h n : ℕ) :
    ∑ i ∈ short h, f i * (if i ≤ n then 1 else 0) = total (min h n) f := by
  unfold total
  rw [← sum_subset (s₁ := short (min h n)) (s₂ := short h)
    (f := fun i => f i * (if i ≤ n then 1 else 0))
    (Ico_subset_Ico_right (by omega : min h n + 1 ≤ h+1)) (by
      intro i hi u
      simp only [short,mem_Ico] at hi u
      rw [ite_eq_right (by omega),mul_zero])]
  apply sum_congr rfl
  intro i hi
  simp only [short,mem_Ico] at hi
  rw [ite_eq_left (by omega),mul_one]

theorem low (w : 1 ≤ L) (l : L ≤ h) (p : 0 < r) :
    (∑ n ∈ short h, raw h n r * step (h-L) n) =
      total (h+L) (atom h r) - total h (atom h r) + 2*total L (atom h r) +
        2*total (L-1) (atom h r) := by
  let f := atom h r
  let s := Ico (h-L+1) (h+1)
  have t : (∑ n ∈ short h, raw h n r * step (h-L) n) = ∑ n ∈ s, raw h n r := by
    rw [← sum_subset (s₁ := s) (s₂ := short h) (f := fun n => raw h n r * step (h-L) n)
      (Ico_subset_Ico_left (by omega : 1 ≤ h-L+1)) (by
        intro i hi u
        simp only [short,s,mem_Ico] at hi u
        simp [step,show ¬ h-L < i by omega])]
    apply sum_congr rfl
    intro i hi
    simp only [s,mem_Ico] at hi
    simp [step,show h-L < i by omega]
  rw [t]
  have b (n) (u : n ∈ s) : raw h n r =
      f (2*h+1-n) + 2*f (h+1-n) + 2*f (h-n) :=
    components h p (by have := (mem_Ico.mp u).1;omega)
  rw [sum_congr rfl b,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  have t₁ : ∑ n ∈ s, f (2*h+1-n) = total (h+L) f - total h f := by
    rw [reflect f (by omega : h+1 ≤ 2*h+1+1),show 2*h+1+1-(h+1)=h+1 by omega,
      show 2*h+1+1-(h-L+1)=h+L+1 by omega,eq_sub_iff_add_eq',total,total]
    exact sum_Ico_consecutive _ (by omega) (by omega)
  have t₂ : ∑ n ∈ s, f (h+1-n) = total L f := by
    rw [reflect f (by omega : h+1 ≤ h+1+1),show h+1+1-(h+1)=1 by omega,
      show h+1+1-(h-L+1)=L+1 by omega];rfl
  have t₃ : ∑ n ∈ s, f (h-n) = total (L-1) f := by
    rw [reflect f (le_refl (h+1)),Nat.sub_self,show h+1-(h-L+1)=L by omega,
      ← sum_Ico_consecutive f (by decide : 0 ≤ 1) w]
    have z : f 0 = 0 := by simp [f,atom]
    simp [total,short,z,Nat.sub_add_cancel w]
  rw [t₁,t₂,t₃]

def debit (h L n : ℕ) :=
  step (h-L) (small (TriangleLift.split h) n) + step (h-L) (TriangleLift.split h n)

theorem high (w : 1 ≤ L) (l : L ≤ h) (p : 0 < r) :
    (∑ n ∈ long h, raw h n r * debit h L n) =
      total (A h L) (atom h r) + total (B h L) (atom h r) := by
  let v := fun i => atom h r i * (if i ≤ cut L then 1 else 0) +
    atom h r i * (if i ≤ 4*L then 1 else 0)
  have t : (∑ n ∈ long h, raw h n r * debit h L n) = ∑ n ∈ long h, v (2*h+1-n) := by
    apply sum_congr rfl
    intro n hn
    simp only [long,mem_Ico] at hn
    have c : raw h n r = atom h r (2*h+1-n) := by
      rw [components h p (by omega : 1 ≤ n),show h+1-n = 0 by omega,show h-n = 0 by omega]
      simp [atom]
    have a : h-L < small (TriangleLift.split h) n ↔ 2*h+1-n ≤ cut L := by
      unfold small TriangleLift.split cut
      omega
    have b : h-L < TriangleLift.split h n ↔ 2*h+1-n ≤ 4*L := by
      unfold TriangleLift.split
      omega
    simp only [c,debit,step,a,b,mul_add,v]
  rw [t,long,reflect v (by omega : 2*h+1 ≤ 2*h+1+1),
    show 2*h+1+1-(2*h+1)=1 by omega,show 2*h+1+1-(h+1)=h+1 by omega]
  change ∑ i ∈ short h, v i = _
  simp only [v,sum_add_distrib,trim,A,B]

theorem average (w : 1 ≤ L) (l : L ≤ h) : Average (tails h L) (balance h L) := by
  have a := EdgeAverage.test h (short h) (fun _ u => (mem_Ico.mp u).1) (step (h-L))
  have b := EdgeAverage.high h (debit h L)
  refine (a.sub b).congr ?_
  intro r p _
  rw [low w l p,high w l p,tails,contrast]
  ring

end Dipolar.WeightTails
