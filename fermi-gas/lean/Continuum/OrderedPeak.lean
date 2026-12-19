module

public import Continuum.SortThresholds
public import Continuum.ListMinimum

/-!
# The two signs of the ordered-simplex maximum

On the ordered simplex the least of the first k permuted observations
is determined by the permutation alone. In the sum over both signs
the linear contribution of that index cancels before integration.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped BigOperators
open Continuum.ThresholdMinimum Continuum.SortThresholds Continuum.ListMinimum
namespace Continuum.OrderedPeak

variable {k n : ℕ} [NeZero k] (h : k ≤ n) (σ : Equiv.Perm (Fin n))

def first (j : Fin k) := σ (Fin.castLE h j)

def least : Fin k :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (first h σ)).choose

theorem rank (j : Fin k) : first h σ (least h σ) ≤ first h σ j := by
  have e := (Finset.exists_mem_eq_inf' Finset.univ_nonempty (first h σ)).choose_spec.2
  rw [least, ← e]
  exact Finset.inf'_le _ (Finset.mem_univ j)

def peak (v : Fin k → ℝ) (x : Fin n → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j =>
    v j-v (least h σ)-(x (first h σ j)-x (first h σ (least h σ))))

def paired (v : Fin k → ℝ) (x : Fin k → ℝ) :=
  2*lowest 0 x - lowest v x - lowest (-v) x

theorem peak_eq (v : Fin k → ℝ) (x : Fin n → ℝ) :
    peak h σ v x =
      x (first h σ (least h σ)) - v (least h σ) - lowest v (x ∘ first h σ) := by
  rw [peak,lowest, Finset.inf'_apply]
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    have e := Finset.inf'_le (fun i => (x ∘ first h σ) i - v i) (Finset.mem_univ j)
    simp only [Function.comp_apply] at *
    linarith
  obtain ⟨j,m,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => (x ∘ first h σ) i - v i)
  rw [e]
  apply le_trans _ (Finset.le_sup' _ m)
  simp only [Function.comp_apply]
  exact le_of_eq (by ring)

theorem pointwise (v : Fin k → ℝ) {x : Fin n → ℝ} (hx : x ∈ cone n) :
    peak h σ v x + peak h σ (-v) x = paired v (x ∘ first h σ) := by
  have e : lowest 0 (x ∘ first h σ) = x (first h σ (least h σ)) := by
    rw [lowest,Finset.inf'_apply]
    simp only [Pi.zero_apply,sub_zero,Function.comp_apply]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ _))
      (Finset.le_inf' _ _ fun j _ => (show StrictMono x from hx).monotone (rank h σ j))
  rw [peak_eq,peak_eq,paired,e,Pi.neg_apply]
  ring

theorem integrable (v : Fin k → ℝ) : Integrable (paired v) (iid (Fin k)) :=
  (((ThresholdMinimum.finite 0).const_mul 2).sub
    (ThresholdMinimum.finite v)).sub (ThresholdMinimum.finite (-v))

theorem expectation (v : Fin k → ℝ) :
    (∫ x, paired v x ∂iid (Fin k)) =
      coupled (List.replicate k 0) - coupled (List.ofFn v) := by
  have e : List.replicate k (0:ℝ) = List.ofFn (0 : Fin k → ℝ) := (List.ofFn_const _ _).symm
  simp only [paired]
  have a : Integrable (fun x => 2*lowest 0 x - lowest v x) (iid (Fin k)) :=
    ((ThresholdMinimum.finite 0).const_mul 2).sub (ThresholdMinimum.finite v)
  rw [integral_sub a (ThresholdMinimum.finite (-v)),
    integral_sub ((ThresholdMinimum.finite 0).const_mul 2) (ThresholdMinimum.finite v),
    integral_const_mul,e,coupled,coupled,List.map_ofFn,List.map_ofFn,mean,mean,mean,mean]
  change 2 * expected (0 : Fin k → ℝ) - expected v - expected (-v) = _
  rw [show Neg.neg ∘ (0 : Fin k → ℝ) = 0 by ext; simp,
    show Neg.neg ∘ v = -v from rfl]
  ring

def integral (v : Fin k → ℝ) :=
  ∫ x in cone n, ∑ σ : Equiv.Perm (Fin n),
    (peak h σ v x + peak h σ (-v) x) ∂iid (Fin n)

theorem evaluate (v : Fin k → ℝ) :
    integral h v = coupled (List.replicate k 0) - coupled (List.ofFn v) := by
  let e := Fin.castLE h
  have a : Integrable (fun x : Fin n → ℝ => paired v (x ∘ e)) (iid (Fin n)) :=
    ((project e (Fin.castLE_injective h)).integrable_comp
      (integrable v).aestronglyMeasurable).mpr (integrable v)
  rw [← expectation,← pull (integrable v) e (Fin.castLE_injective h),← unsort _ a, integral]
  apply setIntegral_congr_fun measurable_cone
  exact fun x hx => Finset.sum_congr rfl fun σ _ => pointwise h σ v hx

end Continuum.OrderedPeak
