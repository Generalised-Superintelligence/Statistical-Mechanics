module

public import Lattice.CycleRigidity
public import Continuum.LogisticWindow
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# The four-point identity determines a symmetric threshold law

The zero scale represents the point mass at the origin. All other
scales give the logistic distribution up to dilation. No density or
moment condition is required.
-/

@[expose] public section
noncomputable section
open Real Filter Set Topology
open MeasureTheory
open Lattice.FourPoint Lattice.HyperbolicLine
open Continuum.LogisticLaw Continuum.LogisticWindow
namespace Lattice.LogisticRigidity

def profile (m : Measure ℝ) (t : ℝ) := (charFun m t).re

def Symmetric (m : Measure ℝ) := m.map (fun x => -x) = m

def logistic (a : ℝ) := law.map (fun u => a*u)

instance probability (a : ℝ) : IsProbabilityMeasure (logistic a) where
  measure_univ := by rw [logistic,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,measure_univ]

variable {m : Measure ℝ} [IsProbabilityMeasure m]

theorem continuous (m : Measure ℝ) [IsProbabilityMeasure m] : Continuous (profile m) :=
  Complex.continuous_re.comp continuous_charFun

theorem zero (m : Measure ℝ) [IsProbabilityMeasure m] : profile m 0 = 1 := by
  rw [profile,charFun_zero,probReal_univ,Complex.ofReal_re]

omit [IsProbabilityMeasure m] in
theorem real (h : Symmetric m) (t : ℝ) : charFun m t = ↑(profile m t) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  have e := charFun_map_mul (μ := m) (-1) t
  simp only [neg_one_mul,charFun_neg] at e
  exact e.symm.trans (congrArg (fun a => charFun a t) h)

theorem evaluate {a t : ℝ} (p : 0 ≤ a) (w : 0 < t) :
    charFun (logistic a) t = ↑(t/model (π*a) t) := by
  rw [logistic,charFun_map_mul]
  rcases p.eq_or_lt with q|q
  · simp [model,← q,charFun_zero,probReal_univ,w.ne']
  have b := reflection (mul_pos q w).ne'
  simp only [phase,Complex.ofReal_mul] at b
  rw [charFun_apply_real,Complex.ofReal_mul a t,b,model,
    ite_eq_right (mul_pos pi_pos q).ne',div_div_eq_mul_div,mul_comm t (π*a),mul_assoc]

theorem determine (h : Symmetric m) :
    Cancels (profile m) ↔ ∃ a : ℝ, 0 ≤ a ∧ m = logistic a := by
  rw [CycleRigidity.characterization (continuous m) (zero m)]
  constructor
  · rintro ⟨k,p,q⟩
    have v := div_nonneg p pi_pos.le
    refine ⟨k/π,v,Measure.ext_of_charFun (funext fun t => ?_)⟩
    have z : ∀ u : ℝ, 0 < u → charFun m u = charFun (logistic (k/π)) u := by
      intro u e
      rw [real h,q _ e,evaluate v e,mul_div_cancel₀ _ pi_ne_zero]
    rcases lt_trichotomy t 0 with l|l|l
    · rw [← neg_neg t,charFun_neg (-t),charFun_neg (μ := logistic (k/π)) (-t),z _ (neg_pos.mpr l)]
    · simp [l,charFun_zero,probReal_univ]
    exact z _ l
  rintro ⟨a,p,rfl⟩
  exact ⟨π*a,mul_nonneg pi_pos.le p,fun t l => by rw [profile,evaluate p l,Complex.ofReal_re]⟩

end Lattice.LogisticRigidity
