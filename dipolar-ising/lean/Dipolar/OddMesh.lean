module

public import Dipolar.WideControl

/-!
# Comparing two midpoint meshes without a limiting integral

A mesh of h positive sites is the positive half of an odd mesh about
zero. The product of two odd mesh sizes supplies a common refinement.
The center cell is treated separately, so no differentiability or even
a specified value at zero is required.
-/

@[expose] public section
noncomputable section
open Finset
open Set (Ioc)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open Dipolar.WideEnclosure (loc grid)

namespace Dipolar.OddMesh

def site (h i : ℕ) := loc h (i+1)
def copies (k : ℕ) := 2*k+1
def refineBy (h k : ℕ) := k+h*copies k
def offset (k i j : ℕ) := k+i*copies k+j
def dev (h k j : ℕ) : ℝ := ((j:ℝ)-k)/width (refineBy h k)
def sample (h : ℕ) (f : ℝ → ℝ) := ∑ i ∈ range h, f (site h i)
def mean (h : ℕ) (f : ℝ → ℝ) := sample h f / width h

variable {h k i j : ℕ}

theorem valid (t : i ∈ range h) : site h i ∈ Ioc (0:ℝ) 1 :=
  let a := grid (Nat.succ_pos i) (mem_range.mp t)
  ⟨a.1,a.2.le⟩

theorem cast (k : ℕ) : (copies k:ℝ) = 2*k+1 := by unfold copies;push_cast;rfl

theorem symmetric (h k : ℕ) : refineBy h k = refineBy k h := by
  unfold refineBy copies;ring

theorem scale (h k : ℕ) : width (refineBy h k) = width h * copies k := by
  rw [cast]
  unfold width refineBy copies
  push_cast
  ring

theorem series (g : ℕ → ℝ) (h k : ℕ) :
    ∑ i ∈ range (refineBy h k), g i =
      (∑ i ∈ range k, g i) + ∑ i ∈ range h, ∑ j ∈ range (copies k), g (offset k i j) := by
  induction h with
  | zero => simp [refineBy]
  | succ h ih =>
    rw [show refineBy (h+1) k = refineBy h k + copies k by unfold refineBy;ring,
      sum_range_add,ih,sum_range_succ,← add_assoc]
    rfl

theorem index (e : i ∈ range h) (j' : j ∈ range (copies k)) :
    offset k i j ∈ range (refineBy h k) := by
  have t := Nat.mul_le_mul_right (copies k) (show i+1 ≤ h from mem_range.mp e)
  rw [Nat.add_mul,one_mul] at t
  simp only [offset,refineBy,mem_range] at *
  omega

theorem position (h k i j : ℕ) :
    site (refineBy h k) (offset k i j) = site h i + dev h k j := by
  have a := dim h
  have b : (0:ℝ) < copies k := by rw [cast];positivity
  unfold site loc dev
  rw [scale]
  unfold offset
  push_cast
  field_simp
  rw [cast]
  ring

theorem linear (n : ℕ) : ∑ j ∈ range n, (j:ℝ) = n*(n-1:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

theorem quadratic (n : ℕ) : ∑ j ∈ range n, (j:ℝ)^2 = n*(n-1:ℝ)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

theorem centered (h k : ℕ) : ∑ j ∈ range (copies k), dev h k j = 0 := by
  unfold dev
  rw [← sum_div,sum_sub_distrib,linear,sum_const,card_range,nsmul_eq_mul,cast]
  rw [show (2*(k:ℝ)+1)*((2*k+1)-1)/2 - (2*k+1)*k = 0 by ring,zero_div]

theorem variance (h k : ℕ) :
    ∑ j ∈ range (copies k), dev h k j ^ 2 ≤ (copies k:ℝ)/(12*width h^2) := by
  have a := dim h
  have b : (0:ℝ) < copies k := by rw [cast];positivity
  simp only [dev,div_pow,sub_sq,← sum_div,sum_add_distrib,sum_sub_distrib,← sum_mul,
    ← mul_sum,linear,quadratic,sum_const,card_range,nsmul_eq_mul,scale]
  field_simp
  rw [cast]
  nlinarith

theorem half_cell (i' : i ∈ range k) : site (refineBy h k) i ≤ 1/(2*width h) := by
  have a := dim h
  have b : (0:ℝ) < copies k := by rw [cast];positivity
  unfold site loc
  rw [scale,div_le_div_iff₀ (by positivity) (by positivity),cast]
  have d : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k from mem_range.mp i')
  push_cast
  nlinarith

theorem half_sum (h k : ℕ) :
    ∑ i ∈ range k, site (refineBy h k) i ≤ (copies k:ℝ)/(8*width h) := by
  have a := dim h
  have b : (0:ℝ) < copies k := by rw [cast];positivity
  simp only [site,loc,Nat.cast_add,Nat.cast_one,← sum_div,sum_add_distrib,linear,sum_const,
    card_range,nsmul_eq_mul,scale]
  field_simp
  rw [cast]
  nlinarith

end Dipolar.OddMesh
