module

public import Continuum.TailMoment

/-!
# Independent logistic thresholds

The product of translated occupations is the probability that the
smallest shifted threshold exceeds the common energy variable. Its
centered integral is Lipschitz in the entire list of shifts.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped BigOperators
open Continuum.OrderedBlocks Continuum.LogisticLaw
namespace Continuum.ThresholdMinimum

theorem integrable : Integrable (fun x : ℝ => x) law :=
  moments.1.mono' (by fun_prop) (ae_of_all _ fun x => by simp)

theorem tail (p : ℝ) : law.real (Ioi p) = occupation p := by
  rw [EdgeCancellation.profile,LogisticLaw.mass]

variable {α : Type*} [Fintype α] [Nonempty α]

def iid (α : Type*) [Fintype α] := Measure.pi fun _ : α => law

instance probability (α : Type*) [Fintype α] : IsProbabilityMeasure (iid α) := by
  unfold iid
  infer_instance

def lowest (v : α → ℝ) : (α → ℝ) → ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i (x : α → ℝ) => x i - v i)

def expected (v : α → ℝ) := ∫ x, lowest v x ∂iid α

theorem measurable (v : α → ℝ) : Measurable (lowest v) := by
  apply Continuous.measurable
  exact Continuous.finset_inf' _ fun _ _ => by fun_prop

theorem finite (v : α → ℝ) : Integrable (lowest v) (iid α) := by
  refine Finset.inf'_mem {f | Integrable f (iid α)}
    (fun _ h _ g => Integrable.inf h g) _ _ _ fun j _ => ?_
  have e : Integrable (fun x : α → ℝ => x j) (iid α) :=
    ((measurePreserving_eval (fun _ : α => law) j).integrable_comp
      (g := fun x => x) (by fun_prop)).mpr integrable
  exact e.sub (integrable_const _)

theorem survival (v : α → ℝ) (p : ℝ) :
    (iid α).real {x | p < lowest v x} = ∏ i, occupation (p+v i) := by
  have k : {x | p < lowest v x} = Set.univ.pi (fun i => Ioi (p+v i)) := by
    ext x
    simp [lowest,Finset.inf'_apply,Finset.lt_inf'_iff,Set.mem_pi,lt_sub_iff_add_lt]
  rw [k,measureReal_def,iid,Measure.pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun _ _ => tail _

theorem centered (v : α → ℝ) :
    Integrable (fun p => (∏ i, occupation (p+v i)) - occupation p) ∧
    (∫ p, (∏ i, occupation (p+v i)) - occupation p) =
      expected v - ∫ x, x ∂law := by
  obtain ⟨i,k⟩ := TailMoment.first (iid α) _ (measurable v) (finite v)
  obtain ⟨j,r⟩ := TailMoment.first law _ (by fun_prop) integrable
  have e (p : ℝ) : (∏ i, occupation (p+v i)) - occupation p =
      TailMoment.centered (iid α) (lowest v) p - TailMoment.centered law (fun x => x) p := by
    rw [TailMoment.centered,TailMoment.centered,survival,←tail]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  simp_rw [e]
  exact ⟨i.sub j,by rw [integral_sub i j,k,r,expected]⟩

theorem lower (u v x : α → ℝ) : lowest u x - ‖u-v‖ ≤ lowest v x := by
  simp only [lowest,Finset.inf'_apply,Finset.le_inf'_iff]
  intro i _
  have w := Finset.inf'_le (fun j => x j-u j) (Finset.mem_univ i)
  have k := norm_le_pi_norm (u-v) i
  rw [Pi.sub_apply,Real.norm_eq_abs] at k
  linarith [neg_le_abs (u i-v i)]

theorem bound (u v : α → ℝ) : |expected u - expected v| ≤ ‖u-v‖ := by
  have k (a b : α → ℝ) : expected a - ‖a-b‖ ≤ expected b := by
    have e := integral_mono ((finite a).sub (integrable_const ‖a-b‖)) (finite b)
      (fun x => lower a b x)
    rwa [show (lowest a - fun _ => ‖a-b‖) = (fun x => lowest a x - ‖a-b‖) from rfl,
      integral_sub (finite a) (integrable_const _),integral_const,probReal_univ,one_smul] at e
  have e := k v u
  rw [norm_sub_rev] at e
  exact abs_sub_le_iff.mpr ⟨by linarith [k u v],by linarith⟩

theorem continuous : Continuous (expected (α := α)) := by
  have l : LipschitzWith 1 (expected (α := α)) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm_sub,Real.norm_eq_abs] using bound u v
  exact l.continuous

end Continuum.ThresholdMinimum
