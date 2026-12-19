module

public import Dipolar.AllTails

/-!
# Local form of the triangle remainder

To estimate the frequency of bad blocks, the triangle cost has to be
visible on configurations. Expand each axial excess into its successive
three-spin increments before applying tail dominance. The resulting
function is pointwise nonnegative, even for a nonstationary array.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open Dipolar.Torus Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.PlaneKernel (Site)
open Dipolar.Triangle Dipolar.TriangleLift Dipolar.HermiteWeights

namespace Dipolar.LocalTriangle

def test (s : ℝ) (u v : Site) (x : Config) :=
  1 + s * (spin 0 x * spin u x) + spin 0 x * spin v x + s * (spin u x * spin v x)

def planar (a b : ℕ) (x : Config) :=
  (test 1 (a,a+b) (a+b,a) x + test 1 (a,-((a:ℤ)+b)) (a+b,-(a:ℤ)) x) / 2

def change (i : ℕ) (x : Config) :=
  test (-1) (1,0) ((i:ℤ)+1,0) x + test (-1) (0,1) (0,(i:ℤ)+1) x

def axial (n : ℕ) (x : Config) := ∑ i ∈ range n, change i x

def localCost (h : ℕ) (x : Config) :=
  balance h (split h) (fun i => axial i x) +
    ∑ i ∈ long h, H h i * planar (small (split h) i) (split h i) x

@[fun_prop] theorem cont_test (s : ℝ) (u v : Site) : Continuous (test s u v) := by
  unfold test; fun_prop
@[fun_prop] theorem cont_planar (a b : ℕ) : Continuous (planar a b) := by
  unfold planar; fun_prop
@[fun_prop] theorem cont_change (i : ℕ) : Continuous (change i) := by
  unfold change; fun_prop
@[fun_prop] theorem cont_axial (i : ℕ) : Continuous (axial i) := by
  unfold axial; fun_prop
@[fun_prop] theorem cont_cost (h : ℕ) : Continuous (localCost h) := by
  unfold localCost balance; fun_prop

theorem test_nn {s : ℝ} (hs : s = 1 ∨ s = -1) (u v : Site) (x : Config) :
    0 ≤ test s u v x := by
  unfold test spin
  rcases hs with rfl|rfl <;> split_ifs <;> norm_num

theorem axial_mono (x : Config) : Monotone (fun i => axial i x) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [axial,sum_range_succ,le_add_iff_nonneg_right,change]
  exact add_nonneg (test_nn (Or.inr rfl) _ _ _) (test_nn (Or.inr rfl) _ _ _)

theorem axial_one (x : Config) : axial 1 x = 0 := by
  simp only [axial,sum_range_one,change,Int.natCast_zero,zero_add,test,spin_sq]
  ring

theorem cost_nn (h : ℕ) (x : Config) : 0 ≤ localCost h x := by
  refine add_nonneg (transfer (legal h) (AllTails.dominates h) (axial_mono x)
    (axial_one x)) (sum_nonneg fun i hi => mul_nonneg
      (HermiteWeights.positive _ (by have := (mem_Ico.mp hi).1; omega)) ?_)
  exact div_nonneg (add_nonneg (test_nn (Or.inl rfl) _ _ _) (test_nn (Or.inl rfl) _ _ _))
    (by norm_num)

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem test_mean (inv : Invariant μ) (s : ℝ) (u v : Site) :
    (∫ x, test s u v x ∂μ) = 1 + s * pair μ u + pair μ v + s * pair μ (v-u) := by
  unfold test
  rw [Corners.add,Corners.add,Corners.add,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,centered inv u v] <;> try fun_prop
  rfl

theorem planar_mean (inv : Invariant μ) (p : Represents (pair μ) ν) (a b : ℕ) :
    (∫ x, planar a b x ∂μ) = ∫ k, face a b k ∂(ν : Measure Space) := by
  have e : ((a+b,a):Site) - ((a,a+b):Site) = ((b:ℤ),-(b:ℤ)) := by ext <;> simp
  have f : ((a+b,-(a:ℤ)):Site) - ((a,-((a:ℤ)+b)):Site) = ((b:ℤ),(b:ℤ)) := by ext <;> simp
  unfold planar face
  rw [integral_div,Corners.add,test_mean inv,test_mean inv,e,f,
    FirstIntegral.split,FirstIntegral.split,FirstIntegral.split,
    integral_const,probReal_univ,one_smul,cross_mean p,cross_mean p,cross_mean p] <;> try fun_prop
  push_cast
  ring

theorem change_mean (inv : Invariant μ) (p : Represents (pair μ) ν) (i : ℕ) :
    (∫ x, change i x ∂μ) = (∫ k, excess (i+1) k ∂(ν : Measure Space)) -
      ∫ k, excess i k ∂(ν : Measure Space) := by
  have e (j : ℕ) : (∫ k, excess j k ∂(ν : Measure Space)) =
      j * ((1-pair μ (1,0)) + (1-pair μ (0,1))) -
      ((1-pair μ (j,0)) + (1-pair μ (0,j))) := by
    unfold excess loss
    rw [integral_sub,integral_const_mul,FirstIntegral.split,FirstIntegral.split] <;>
      try first | exact LinearFilter.integrable (by fun_prop) | fun_prop
    simp only [integral_sub (integrable_const _) (Torus.integrable _),integral_const,
      probReal_univ,one_smul,Nat.cast_one]
    rw [p,p,p,p]
  unfold change
  rw [Corners.add,test_mean inv,test_mean inv,e,e] <;> try fun_prop
  simp only [Prod.mk_sub_mk,add_sub_cancel_right,sub_zero]
  push_cast
  ring

theorem axial_mean (inv : Invariant μ) (p : Represents (pair μ) ν) (n : ℕ) :
    (∫ x, axial n x ∂μ) = ∫ k, excess n k ∂(ν : Measure Space) := by
  unfold axial
  rw [integral_finsetSum _ fun i _ => Corners.integrable (cont_change i)]
  simp_rw [change_mean inv p]
  rw [sum_range_sub (fun i => ∫ k, excess i k ∂(ν : Measure Space))]
  simp [excess,loss,show ((0,0):Site) = 0 by rfl,mode_zero]

theorem mean (inv : Invariant μ) (p : Represents (pair μ) ν) (h : ℕ) :
    (∫ x, localCost h x ∂μ) = ∫ k, Q h (split h) k ∂(ν : Measure Space) := by
  have t (s : Finset ℕ) (g : ℕ → Space → ℝ) (u : ∀ i, Continuous (g i)) :
      (∫ k, ∑ i ∈ s, H h i * g i k ∂(ν : Measure Space)) =
        ∑ i ∈ s, H h i * ∫ k, g i k ∂(ν : Measure Space) := by
    rw [integral_finsetSum s (fun i _ => (LinearFilter.integrable (u i)).const_mul _)]
    simp only [integral_const_mul]
  have r (s : Finset ℕ) (g : ℕ → Config → ℝ) (u : ∀ i, Continuous (g i)) :
      (∫ x, ∑ i ∈ s, H h i * g i x ∂μ) =
        ∑ i ∈ s, H h i * ∫ x, g i x ∂μ := by
    rw [integral_finsetSum s (fun i _ => (Corners.integrable (u i)).const_mul _)]
    simp only [integral_const_mul]
  unfold localCost Q balance
  rw [Corners.add,integral_sub,
    r _ axial cont_axial,r _ (fun i x => axial (small (split h) i) x + axial (split h i) x)
      (by intro i; fun_prop),r _ (fun i => planar (small (split h) i) (split h i))
      (fun _ => cont_planar _ _)] <;>
    try first | exact Corners.integrable (by fun_prop) | fun_prop
  rw [FirstIntegral.split,integral_sub,
    t _ excess cont_excess,t _ (fun i k => excess (small (split h) i) k + excess (split h i) k)
      (by intro i; fun_prop),t _ (fun i => face (small (split h) i) (split h i))
      (fun _ => cont_face _ _)] <;>
    try first | exact LinearFilter.integrable (by fun_prop) | fun_prop
  simp_rw [FirstIntegral.split (cont_excess _) (cont_excess _),
    Corners.add (cont_axial _) (cont_axial _),axial_mean inv p,planar_mean inv p]

end Dipolar.LocalTriangle
