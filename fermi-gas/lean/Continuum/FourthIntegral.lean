module

public import Continuum.FrequencyLists

/-!
# Six balanced sign vectors

This is the integral of the maximum formula before changing to spacing
coordinates. It is stated with a single sign at a time and uses the
strict ordering cone with its unnormalized product measure.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped BigOperators
open Continuum.ThresholdMinimum Continuum.SortThresholds Continuum.OrderedPeak
open Continuum.FrequencyLists Continuum.SimplexCancellation
open Continuum.BlockOrders Continuum.OrbitAverage
namespace Continuum.FourthIntegral

variable {k n : ℕ} [NeZero k] (h : k ≤ n)

theorem finite_peak (σ : Equiv.Perm (Fin n)) (v : Fin k → ℝ) :
    Integrable (peak h σ v) (iid (Fin n)) := by
  have a : Integrable (fun x : Fin n → ℝ => x (first h σ (least h σ))) (iid (Fin n)) :=
    ((measurePreserving_eval (fun _ : Fin n => LogisticLaw.law) _).integrable_comp
      (g := fun x => x) (by fun_prop)).mpr ThresholdMinimum.integrable
  have e : Function.Injective (first h σ) :=
    σ.injective.comp (Fin.castLE_injective h)
  have t := ((project _ e).integrable_comp
    (ThresholdMinimum.finite v).aestronglyMeasurable).mpr (ThresholdMinimum.finite v)
  rw [funext (peak_eq h σ v)]
  exact (a.sub (integrable_const _)).sub t

def single (v : Fin k → ℝ) :=
  ∫ x in cone n, ∑ σ : Equiv.Perm (Fin n), peak h σ v x ∂iid (Fin n)

theorem add (v : Fin k → ℝ) :
    OrderedPeak.integral h v = single h v + single h (-v) := by
  have i (w : Fin k → ℝ) : Integrable
      (fun x => ∑ σ : Equiv.Perm (Fin n), peak h σ w x) (iid (Fin n)) :=
    integrable_finsetSum _ fun σ _ => finite_peak h σ w
  simp_rw [OrderedPeak.integral,Finset.sum_add_distrib]
  exact integral_add (i v).integrableOn (i (-v)).integrableOn

def raw (n : ℕ) (v : List ℝ) : ℝ :=
  if t : 0 < v.length ∧ v.length ≤ n then
    letI : NeZero v.length := ⟨t.1.ne'⟩
    single t.2 v.get
  else 0

theorem same_length {v : List ℝ} (e : v.length = k) :
    raw n v = single h (fun i => v.get (Fin.cast e.symm i)) := by
  subst k
  rw [raw,dite_eq_left ⟨Nat.pos_of_ne_zero (NeZero.ne _),h⟩]
  rfl

theorem both (n : ℕ) (v : List ℝ) : peaks n v = raw n v + raw n (v.map Neg.neg) := by
  by_cases a : 0 < v.length ∧ v.length ≤ n
  · have : NeZero v.length := ⟨a.1.ne'⟩
    rw [peaks,dite_eq_left a,add,same_length a.2 (v := v) rfl,
      same_length a.2 (List.length_map _)]
    congr 2
    ext i
    simp
  simp [peaks,raw,a]

theorem neg_sum (w : List ℝ) : (w.map Neg.neg).sum = -w.sum := by
  induction w with
  | nil => simp
  | cons t w ih => simp [ih,add_comm]

theorem neg_partials (m : List ℕ) (v : List ℝ) (p : ℝ) :
    partials m (v.map Neg.neg) (-p) = (partials m v p).map Neg.neg := by
  induction m generalizing v p with
  | nil => simp [partials]
  | cons n m ih =>
    rw [partials,partials,←List.map_take,←List.map_drop,neg_sum,
      show -p + -(v.take n).sum = -(p + (v.take n).sum) by ring,ih,List.map_cons]

def integral (v : List ℝ) := ∑ m ∈ compositions fourLabels,
  coefficient fourLabels.card m * raw fourLabels.card (partials m v 0)

theorem split (v : List ℝ) :
    profile fourLabels v = integral v + integral (v.map Neg.neg) := by
  have k (m : List ℕ) : partials m (v.map Neg.neg) 0 = (partials m v 0).map Neg.neg := by
    simpa using neg_partials m v 0
  simp_rw [profile,both,integral,k,mul_add,Finset.sum_add_distrib]

theorem balanced (x : ℝ) :
    integral [x,x,-x,-x] + integral [x,-x,x,-x] + integral [x,-x,-x,x] +
    integral [-x,x,x,-x] + integral [-x,x,-x,x] + integral [-x,-x,x,x] = 0 := by
  have e := six x
  simp only [split,List.map_cons,List.map_nil,neg_neg] at e
  linarith only [e]

end Continuum.FourthIntegral
