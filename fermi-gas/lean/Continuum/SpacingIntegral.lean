module

public import Continuum.SpacingCoordinates

/-!
# The logistic four-point spacing integral

The integral below is the left side of equation (4.81) in
arXiv:1504.06455v2. The six summands are written separately so no
group-action convention is implicit in the statement. The proof
also works if every frequency is scaled by the same real number.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.LogisticDensity Continuum.ThresholdMinimum Continuum.SortThresholds
open Continuum.OrderedPeak Continuum.FrequencyLists Continuum.BlockOrders
open Continuum.FourthIntegral Continuum.OrbitAverage Continuum.SpacingCoordinates
namespace Continuum.SpacingIntegral

def maxima (v : List ℝ) (x : Fin 4 → ℝ) : ℝ :=
  if h : 0 < v.length ∧ v.length ≤ 4 then
    letI : NeZero v.length := ⟨h.1.ne'⟩
    ∑ σ : Equiv.Perm (Fin 4), peak h.2 σ v.get x
  else 0

theorem finite (v : List ℝ) : Integrable (maxima v) (iid (Fin 4)) := by
  by_cases h : 0 < v.length ∧ v.length ≤ 4
  · have : NeZero v.length := ⟨h.1.ne'⟩
    unfold maxima
    simp only [dite_eq_left h]
    exact integrable_finsetSum _ fun σ _ => finite_peak h.2 σ v.get
  unfold maxima
  simp [h]

theorem translate (v : List ℝ) (t : ℝ) (z : Gaps) :
    maxima v (vector (walk (t,z))) = maxima v (atZero z) := by
  unfold maxima
  split
  · refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [peak,SpacingCoordinates.coordinate,add_sub_add_left_eq_sub]
  rfl

theorem recover (v : List ℝ) :
    (∫ x in cone 4, maxima v x ∂iid (Fin 4)) = raw 4 v := by
  by_cases h : 0 < v.length ∧ v.length ≤ 4
  · simp only [maxima,raw,dite_eq_left h,single]
  simp [maxima,h,raw]

def kernel (v : List ℝ) (z : Gaps) :=
  ∑ m ∈ compositions fourLabels,
    coefficient 4 m * maxima (partials m v 0) (atZero z)

def contribution (v : List ℝ) :=
  ∫ z in sector, theta z * kernel v z

theorem identify (v : List ℝ) : contribution v = FourthIntegral.integral v := by
  have c : fourLabels.card = 4 := by decide
  have e (m : List ℕ) := spacing _ (finite (partials m v 0)) (translate (partials m v 0))
  have q (z : Gaps) : theta z * kernel v z =
      ∑ m ∈ compositions fourLabels,
        coefficient 4 m * (theta z * maxima (partials m v 0) (atZero z)) := by
    rw [kernel,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [contribution,q,FourthIntegral.integral,c]
  rw [integral_finsetSum _ (fun m _ => (e m).1.const_mul (coefficient 4 m))]
  exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul,(e m).2,recover]

def balancedSum (x : ℝ) :=
  contribution [x,x,-x,-x] + contribution [x,-x,x,-x] + contribution [x,-x,-x,x] +
  contribution [-x,x,x,-x] + contribution [-x,x,-x,x] + contribution [-x,-x,x,x]

theorem vanish (x : ℝ) : balancedSum x = 0 := by
  simp only [balancedSum,identify]
  exact balanced x

theorem equation_4_81 : balancedSum 1 = 0 := vanish 1

end Continuum.SpacingIntegral
