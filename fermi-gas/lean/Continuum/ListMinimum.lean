module

public import Continuum.MarkedMinimum

/-!
# Translation of a list of shifts

Moving all shifts by a common amount subtracts it from the mean
minimum. Pairing a list and its negative removes the common shift.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped BigOperators
open Continuum.OrderedBlocks Continuum.LogisticLaw
open Continuum.ThresholdMinimum Continuum.MarkedPartitions
namespace Continuum.ListMinimum

def density (v : List ℝ) (p : ℝ) :=
  (v.map fun a => occupation (p+a)).prod - occupation p

def bare (v : List ℝ) := ∫ p, density v p

def coupled (v : List ℝ) := bare v + bare (v.map Neg.neg)

theorem ofFn {n : ℕ} (u : Fin n → ℝ) (p : ℝ) :
    density (List.ofFn u) p = (∏ i, occupation (p+u i)) - occupation p := by
  rw [density,List.map_ofFn,List.prod_ofFn]
  rfl

theorem mean {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    bare (List.ofFn u) = expected u - ∫ x, x ∂law := by
  simp_rw [bare,ofFn]
  exact (centered u).2

theorem finite {v : List ℝ} (h : v ≠ []) : Integrable (density v) := by
  have : NeZero v.length := ⟨by simpa using h⟩
  have e := (centered v.get).1
  simp_rw [← ofFn, List.ofFn_get] at e
  exact e

theorem transfer (t : ℝ) :
    Integrable (fun p => occupation (p+t) - occupation p) ∧
    (∫ p, occupation (p+t) - occupation p) = -t := by
  obtain ⟨i,a⟩ := TailMoment.first law (fun x => x-t) (by fun_prop)
    (ThresholdMinimum.integrable.sub (integrable_const t))
  obtain ⟨j,b⟩ := TailMoment.first law _ (by fun_prop) ThresholdMinimum.integrable
  have v (p : ℝ) : occupation (p+t) - occupation p =
      TailMoment.centered law (fun x => x-t) p - TailMoment.centered law (fun x => x) p := by
    rw [←ThresholdMinimum.tail,←ThresholdMinimum.tail,TailMoment.centered,TailMoment.centered,
      show {x : ℝ | p < x-t} = Ioi (p+t) by ext; simp [lt_sub_iff_add_lt]]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  simp_rw [v]
  refine ⟨i.sub j,?_⟩
  rw [integral_sub i j,a,b,integral_sub ThresholdMinimum.integrable (integrable_const t),
    integral_const,probReal_univ,one_smul]
  ring

theorem shift_mean {v : List ℝ} (h : v ≠ []) (t : ℝ) :
    bare (v.map (fun a => t+a)) = bare v - t := by
  have k (p : ℝ) : density (v.map (fun a => t+a)) p =
      density v (p+t) + (occupation (p+t) - occupation p) := by
    simp [density,Function.comp_def,add_assoc]
  simp_rw [bare,k]
  rw [integral_add ((finite h).comp_add_right _) (transfer t).1,
    integral_add_right_eq_self,(transfer t).2,sub_eq_add_neg]

theorem translate {v : List ℝ} (h : v ≠ []) (t : ℝ) :
    coupled (v.map (fun a => t+a)) = coupled v := by
  have k : (v.map (fun a => t+a)).map Neg.neg =
      (v.map Neg.neg).map (fun a => -t+a) := by simp [Function.comp_def,add_comm]
  rw [coupled,coupled,shift_mean h,k,shift_mean (by simpa using h)]
  ring

theorem perm {v w : List ℝ} (e : v.Perm w) : coupled v = coupled w := by
  have k {x y : List ℝ} (q : x.Perm y) : bare x = bare y := by
    have m (p : ℝ) : density x p = density y p := by
      rw [density,density,(q.map (fun z => occupation (p+z))).prod_eq]
    rw [bare,bare,funext m]
  rw [coupled,coupled,k e,k (e.map Neg.neg)]

end Continuum.ListMinimum
