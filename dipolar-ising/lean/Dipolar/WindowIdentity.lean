module

public import Dipolar.RectangleFlip

/-!
# A finite Jacobi product on an alternating interval

One step of the product acts as a multiple of the identity plus a
discrete Laplacian. Summing the Laplacian over two copies of the
interval leaves only boundary values.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SpectralGap (sign sign_eq sign_neg sign_zero sign_norm)
open Dipolar.PlaneEnergy (sign_add sign_square)
namespace Dipolar.WindowIdentity

def lap (g : ℤ → ℝ) (k : ℤ) := 2*g k - g (k-1) - g (k+1)

def window (m : ℕ) (g : ℤ → ℝ) := ∑ i ∈ range m, ∑ j ∈ range m, g ((i:ℤ)-j)

def twisted (c : ℤ → ℝ) (k : ℤ) := sign k * c k

def correction (q : ℝ) (n m : ℕ) := window m (twisted (coeff q n)) - m * raw q n π

theorem row (m : ℕ) (g : ℤ → ℝ) (i : ℤ) :
    ∑ j ∈ range m, lap g (i-j) = (g i - g (i-m)) - (g (i+1) - g (i+1-m)) := by
  let f := fun j : ℕ => g (i-j) - g (i+1-j)
  calc
    _ = ∑ j ∈ range m, (f j - f (j+1)) := by
      apply sum_congr rfl
      intro j _
      simp only [lap,f,Nat.cast_succ,show i+1-j = i-(j:ℤ)+1 by omega,
        show i+1-(j+1:ℤ) = i-(j:ℤ) by omega,sub_add_eq_sub_sub]
      ring
    _ = _ := by
      rw [sum_range_sub']
      simp only [f,Nat.cast_zero,sub_zero]
      ring

theorem boundary (m : ℕ) (g : ℤ → ℝ) :
    window m (lap g) = 2*g 0 - g m - g (-m) := by
  let f := fun i : ℕ => g i - g ((i:ℤ)-m)
  calc
    _ = ∑ i ∈ range m, (f i - f (i+1)) := by
      unfold window
      exact sum_congr rfl fun i _ => by simpa only [f,Nat.cast_succ] using row m g i
    _ = _ := by
      rw [sum_range_sub']
      simp only [f,Nat.cast_zero,sub_self,zero_sub]
      ring

theorem zero (q : ℝ) (m : ℕ) : correction q 0 m = 0 := by
  have h (i j : ℕ) : twisted (coeff q 0) ((i:ℤ)-j) = if i = j then 1 else 0 := by
    by_cases r : i = j
    · simp [twisted,coeff,r,sign_zero]
    · simp [twisted,coeff,sub_eq_zero,r]
  have b : (range m).filter (fun x => x < m) = range m := filter_true_of_mem fun _ v => mem_range.mp v
  simp [correction,window,raw_zero,h,b]

theorem increment (q : ℝ) (n : ℕ) (k : ℤ) :
    twisted (coeff q (n+1)) k =
      (1-factor q n)^2 * twisted (coeff q n) k + factor q n * lap (twisted (coeff q n)) k := by
  simp only [twisted,coeff,lap,sub_eq_add_neg,sign_add,sign_neg,SpectralGap.sign_one]
  ring

variable {q : ℝ}

theorem recurrence (p : 0 < q) (l : q < 1) (n m : ℕ) :
    correction q (n+1) m = (1-factor q n)^2 * correction q n m +
      2 * factor q n * (coeff q n 0 - sign m * coeff q n m) := by
  have e : window m (twisted (coeff q (n+1))) =
      (1-factor q n)^2 * window m (twisted (coeff q n)) +
        factor q n * window m (lap (twisted (coeff q n))) := by
    simp only [window,increment,sum_add_distrib,← mul_sum]
  rw [correction,e,boundary,product_step p l,correction]
  simp only [twisted,sign_zero,sign_neg,GaussianProduct.even,multiplier,cos_pi]
  ring

end Dipolar.WindowIdentity
