module

public import Dipolar.SineBlock
public import Dipolar.EdgeMean

/-!
# Hermite weights for an arbitrary pair of successive periods

The interpolating polynomial has degree 2h. Its nonconstant cosine
coefficients are positive sums of three Green blocks. Only the
longest block contributes above h, where a translation by h gives
another block of length h+1.
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open Dipolar.SineBlock Dipolar.EdgeMean Dipolar.PhysicalMix

namespace Dipolar.HermiteWeights

def all (h : ℕ) := Ico 1 (2*h+1)
def short (h : ℕ) := Ico 1 (h+1)
def long (h : ℕ) := Ico (h+1) (2*h+1)
def scale (h : ℕ) (r : ℝ) := (1+r^h)^2 * (1+r^(h+1))^2
def block (r : ℝ) (j n : ℕ) := if n < j then coeff r j n else 0
def raw (h n : ℕ) (r : ℝ) :=
  (block r (2*h+1) n + 2*r^h*block r (h+1) n + 2*r^(h+1)*block r h n)/(r*scale h r)
def H (h n : ℕ) := mean (raw h n)

variable {r : ℝ} {h n j : ℕ}

theorem scale_ge (h : ℕ) (p : 0 ≤ r) : 1 ≤ scale h r :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [pow_nonneg p h]))
    (one_le_pow₀ (by linarith only [pow_nonneg p (h+1)]))

theorem bounds (j : ℕ) (p : 0 < r) (u : r < 1) (t : 1 ≤ n) :
    0 ≤ block r j n ∧ block r j n ≤ r := by
  unfold block
  split
  · rename_i a
    exact ⟨SineBlock.nonnegative p.le u.le a.le,
      (sub_le_self _ (by positivity)).trans (by simpa using pow_le_pow_of_le_one p.le u.le t)⟩
  · exact ⟨le_rfl,p.le⟩

theorem bounded (h : ℕ) (p : 0 < r) (u : r < 1) (t : 1 ≤ n) :
    0 ≤ raw h n r ∧ raw h n r ≤ 5 := by
  have b : 1 ≤ scale h r := scale_ge _ p.le
  have z : 0 < scale h r := by linarith
  have a (i j : ℕ) : 0 ≤ r^i * block r j n ∧ r^i * block r j n ≤ r :=
    ⟨mul_nonneg (by positivity) (bounds j p u t).1,
      (mul_le_of_le_one_left (bounds j p u t).1 (pow_le_one₀ p.le u.le)).trans (bounds j p u t).2⟩
  unfold raw
  constructor
  · exact div_nonneg (by linarith only [(bounds (2*h+1) p u t).1,(a h (h+1)).1,(a (h+1) h).1])
      (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [(bounds (2*h+1) p u t).2,(a h (h+1)).2,(a (h+1) h).2,
      mul_le_mul_of_nonneg_left b p.le]

theorem integrable (h : ℕ) (t : 1 ≤ n) : Integrable (weighted (raw h n)) (law false) := by
  have e (i : ℕ) : Measurable fun r => block r i n := by
    unfold block coeff
    split <;> fun_prop
  exact EdgeMean.bounded (b := 5) (by unfold raw scale; fun_prop) (fun _ p u => bounded h p u t)

theorem positive (h : ℕ) (t : 1 ≤ n) : 0 ≤ H h n := by
  apply integral_nonneg_of_ae
  filter_upwards [valid false] with k hk
  exact mul_nonneg hk.1.le (bounded h hk.2.1 hk.2.2 t).1

theorem split (h : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ all h, f n = ∑ n ∈ short h, f n + ∑ n ∈ long h, f n :=
  (sum_Ico_consecutive f (by omega : 1 ≤ h+1) (by omega : h+1 ≤ 2*h+1)).symm

theorem combine (v : ℕ → ℝ) (hj : j ≤ 2*h+1) (r : ℝ) :
    (∑ n ∈ all h, block r j n * v n) = test r j v := by
  unfold test
  rw [← sum_subset (s₁ := Ico 1 j) (s₂ := all h) (f := fun n => block r j n * v n)
    (Ico_subset_Ico_right hj) (by
      intro i u k
      have l := (mem_Ico.mp u).1
      have d : ¬ i < j := fun lt => k (mem_Ico.mpr ⟨l,lt⟩)
      simp [block,d])]
  exact sum_congr rfl fun n hn => by rw [block,ite_eq_left (mem_Ico.mp hn).2]

theorem combine_all (v : ℕ → ℝ) (h : ℕ) (r : ℝ) :
    (∑ n ∈ all h, raw h n r * v n) =
      (test r (2*h+1) v + 2*r^h*test r (h+1) v + 2*r^(h+1)*test r h v)/(r*scale h r) := by
  simp only [raw,div_mul_eq_mul_div,add_mul,mul_assoc,← sum_div,sum_add_distrib,← mul_sum]
  rw [combine v (le_refl (2*h+1)),combine v (show h+1 ≤ 2*h+1 by omega),
    combine v (show h ≤ 2*h+1 by omega)]

theorem translate (a : n ∈ short h) (r : ℝ) :
    raw h (h+n) r = (r^h * coeff r (h+1) n)/(r*scale h r) := by
  obtain ⟨l,u⟩ := mem_Ico.mp a
  simp only [raw,block,ite_eq_left (show h+n < 2*h+1 by omega),ite_eq_right (show ¬ h+n < h+1 by omega),
    ite_eq_right (show ¬ h+n < h by omega),mul_zero,add_zero,coeff,
    show 2*(2*h+1)-(h+n) = h+(2*(h+1)-n) by omega,pow_add,mul_sub]

theorem high (v : ℕ → ℝ) (h : ℕ) (r : ℝ) :
    (∑ n ∈ long h, raw h n r * v n) =
      (r^h * test r (h+1) (fun n => v (h+n)))/(r*scale h r) := by
  conv_lhs =>
    rw [long,show 2*h+1 = h+1+h by omega,show h+1 = 1+h by omega]
  rw [show 1+h+h = h+1+h by omega,← sum_Ico_add _ 1 (h+1) h,test,mul_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  rw [translate hi,div_mul_eq_mul_div,mul_assoc]

end Dipolar.HermiteWeights
