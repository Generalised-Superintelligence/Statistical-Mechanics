module

public import Dipolar.OddMesh

/-!
# Error of a finite midpoint comparison

The centered first-order terms cancel inside each refined cell.
The bound at zero enters only through the initial half cell.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.OddMesh
open Set (Ioc)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)

namespace Dipolar.MeshError

structure Estimate (f : ℝ → ℝ) (L R : ℝ) : Prop where
  slope : ∀ s ∈ Ioc (0:ℝ) 1, ∃ a : ℝ, ∀ y ∈ Ioc (0:ℝ) 1,
    |f y - f s - a*(y-s)| ≤ L/2*(y-s)^2
  initial : ∀ s ∈ Ioc (0:ℝ) (1/64), |f s| ≤ R*s
  curvature : 0 ≤ L
  rate : 0 ≤ R

variable {h k i : ℕ} {f : ℝ → ℝ} {L R : ℝ}

theorem cell (d : Estimate f L R) (t : i ∈ range h) (k : ℕ) :
    |(∑ j ∈ range (copies k), f (site (refineBy h k) (offset k i j))) -
      copies k * f (site h i)| ≤ (copies k:ℝ)*L/(24*width h^2) := by
  obtain ⟨a,g⟩ := d.slope _ (valid t)
  let v := fun j => f (site (refineBy h k) (offset k i j)) - f (site h i) - a*dev h k j
  have p (j : ℕ) (e : j ∈ range (copies k)) : |v j| ≤ L/2 * dev h k j ^ 2 := by
    have z := g _ (valid (index t e))
    rw [show site (refineBy h k) (offset k i j) - site h i = dev h k j by rw [position];ring]
      at z
    exact z
  have b := (abs_sum_le_sum_abs v _).trans (sum_le_sum p)
  rw [← mul_sum] at b
  apply le_trans _ (show L/2*((copies k:ℝ)/(12*width h^2)) ≤ copies k*L/(24*width h^2)
    by exact le_of_eq (by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left (variance h k) (div_nonneg d.curvature (by norm_num)))
  simpa only [v,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,centered,
    mul_zero,sub_zero] using b

theorem half (d : Estimate f L R) (w : 32 ≤ width h) (k : ℕ) :
    |∑ i ∈ range k, f (site (refineBy h k) i)| ≤ (copies k:ℝ)*R/(8*width h) := by
  have p (i : ℕ) (e : i ∈ range k) :
      |f (site (refineBy h k) i)| ≤ R*site (refineBy h k) i := by
    have g : 0 < site (refineBy h k) i := by unfold site WideEnclosure.loc;have := dim (refineBy h k);positivity
    exact d.initial _ ⟨g,(half_cell e).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum p)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (half_sum h k) d.rate).trans (le_of_eq (by ring))

theorem deviation (d : Estimate f L R) (w : 32 ≤ width h) (k : ℕ) :
    |sample (refineBy h k) f - copies k * sample h f| ≤
      copies k/width h * (L/24+R/8) := by
  let g := fun i => (∑ j ∈ range (copies k), f (site (refineBy h k) (offset k i j))) -
    copies k * f (site h i)
  have j := (abs_sum_le_sum_abs g _).trans
    (sum_le_sum (fun i hi => cell d (h:=h) (i:=i) hi k))
  rw [sum_const,card_range,nsmul_eq_mul] at j
  have e : (h:ℝ) ≤ width h := by unfold width;linarith
  have a := d.curvature
  have b := dim h
  have u := j.trans (mul_le_mul_of_nonneg_right e
    (by positivity : 0 ≤ (copies k:ℝ)*L/(24*width h^2)))
  unfold g at u
  rw [sum_sub_distrib,← mul_sum] at u
  unfold sample
  rw [series (fun i => f (site (refineBy h k) i)),add_sub_assoc]
  refine (abs_add_le _ _).trans ((add_le_add (half d w k) u).trans ?_)
  exact le_of_eq (by field_simp;ring)

theorem refine_error (d : Estimate f L R) (w : 32 ≤ width h) (k : ℕ) :
    |mean (refineBy h k) f - mean h f| ≤ (L/24+R/8)/width h^2 := by
  have a := dim h
  have b : (0:ℝ) < copies k := by rw [OddMesh.cast];positivity
  rw [mean,mean,scale,show sample h f / width h =
    copies k * sample h f / (width h * copies k) by field_simp,
    ← sub_div,abs_div,abs_of_pos (show 0 < width h*copies k by positivity),
    div_le_iff₀ (by positivity)]
  exact (deviation d w k).trans (le_of_eq (by field_simp))

theorem comparison (d : Estimate f L R) (w : 32 ≤ width h) (p : 32 ≤ width k) :
    |mean h f - mean k f| ≤ (L/24+R/8)*(1/width h^2 + 1/width k^2) := by
  have a := refine_error d w k
  have b := refine_error d p h
  rw [symmetric k h] at b
  rw [abs_sub_comm] at a
  apply le_trans (abs_sub_le _ (mean (refineBy h k) f) _)
  exact (add_le_add a b).trans (le_of_eq (by ring))

end Dipolar.MeshError
